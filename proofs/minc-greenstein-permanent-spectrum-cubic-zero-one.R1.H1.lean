import OMAReductions.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1

-- Step minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H1: hypothesis H1 of reduction minc-greenstein-permanent-spectrum-cubic-zero-one.R1
-- Credit: @TurtlesMaster1

namespace OMA.MincGreensteinH1
open Finset
open scoped Classical
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1

/-! ## Part 1: Values, bitmasks, and disconnected block factorization -/

private def values (n : ℕ) : List ℕ :=
  if n = 3 then [6] else
  if n = 4 then [9] else
  if n = 5 then [12,13] else
  if n = 6 then [17,18,20,36] else
  if n = 7 then [24,25,26,27,30,31,32,54] else
  if n = 8 then [33,34,35,36,37,38,39,40,41,42,44,45,48,49,52,72,78,81] else
  if n = 9 then [42,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,62,63,64,66,68,70,72,78,84,102,108,117,120,216] else
  [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,92,93,94,96,97,98,100,101,102,104,105,106,108,110,112,114,117,125,126,136,144,150,153,156,162,169,180,186,192,324]

private def valMask (n : ℕ) : ℕ :=
  if n = 3 then 64 else
  if n = 4 then 512 else
  if n = 5 then 12288 else
  if n = 6 then 68720918528 else
  if n = 7 then 18014406277332992 else
  if n = 8 then 2724805466025373907025920 else
  if n = 9 then 105312291668557186697918027685166143403328836448259638069362163712 else
  34175792574734561318320347298712833833649649072406226339024593532238904108513491609943046713507840

private lemma valMask_lt (n : ℕ) (h3 : 3 ≤ n) (h10 : n ≤ 10) : valMask n < 2 ^ 330 := by
  interval_cases n <;> decide

private lemma testBit_false_of_lt {m v : ℕ} (h : m < 2 ^ v) : m.testBit v = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

set_option maxHeartbeats 2000000 in
private lemma valMask_table :
    (List.range' 3 8).all (fun m =>
      (List.range 330).all (fun u => !(valMask m).testBit u || (values m).contains u)) = true := by
  decide +kernel

private lemma mem_values_of_testBit (n : ℕ) (h3 : 3 ≤ n) (h10 : n ≤ 10) (v : ℕ)
    (h : (valMask n).testBit v = true) : v ∈ values n := by
  have hv : v < 330 := by
    by_contra hge
    have hpow : 2 ^ 330 ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have hf := testBit_false_of_lt (lt_of_lt_of_le (valMask_lt n h3 h10) hpow)
    rw [hf] at h
    exact Bool.false_ne_true h
  have hn : n ∈ List.range' 3 8 := List.mem_range'.mpr ⟨n - 3, by omega, by omega⟩
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp valMask_table n hn) v (List.mem_range.mpr hv)
  simp only [h, Bool.not_true, Bool.false_or] at h1
  exact List.contains_iff_mem.mp h1

set_option maxHeartbeats 2000000 in
private lemma factor_values_table :
    (List.range' 3 5).all (fun a =>
      (List.range' 3 (8 - a)).all (fun b =>
        (values a).all (fun x =>
          (values b).all (fun y => (values (a + b)).contains (x * y))))) = true := by
  decide +kernel

private lemma factor_values_small (a b : ℕ) (ha : 3 ≤ a) (hb : 3 ≤ b) (hab : a + b ≤ 10)
    (x y : ℕ) (hx : x ∈ values a) (hy : y ∈ values b) : x * y ∈ values (a + b) := by
  have ha' : a ∈ List.range' 3 5 := List.mem_range'.mpr ⟨a - 3, by omega, by omega⟩
  have hb' : b ∈ List.range' 3 (8 - a) := List.mem_range'.mpr ⟨b - 3, by omega, by omega⟩
  have h1 := List.all_eq_true.mp factor_values_table a ha'
  have h2 := List.all_eq_true.mp h1 b hb'
  have h3 := List.all_eq_true.mp h2 x hx
  have h4 := List.all_eq_true.mp h3 y hy
  exact List.contains_iff_mem.mp h4

/-! ## Part 2: Kronecker permanent for general 1 ≤ n ≤ 10 (radix 2^16) -/

private lemma sum_pow_two_range (n : ℕ) : (∑ u ∈ range n, (2 : ℕ) ^ u) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega

private lemma no_carry_n (n : ℕ) {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (small : s.card ≤ n) (eq : (∑ i ∈ s, 2 ^ (f i)) = 2 ^ n - 1) :
    s.card = n ∧ Set.InjOn f s := by
  by_cases hi : Set.InjOn f s
  · have bounded : s.image f ⊆ range n := by
      intro j hj
      obtain ⟨i, mem, rfl⟩ := mem_image.mp hj
      have le : 2 ^ (f i) ≤ ∑ u ∈ s, 2 ^ (f u) :=
        single_le_sum (f := fun u => (2 : ℕ) ^ (f u)) (fun _ _ => Nat.zero_le _) mem
      rw [eq] at le
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega))
    have full : s.image f = range n := by
      by_contra h
      obtain ⟨j, hj, out⟩ := (ssubset_iff_of_subset bounded).mp (lt_of_le_of_ne bounded h)
      have sub : s.image f ⊆ (range n).erase j := by
        intro u hu
        exact mem_erase.mpr ⟨fun e => out (e ▸ hu), bounded hu⟩
      have le := sum_le_sum_of_subset (f := fun u : ℕ => 2 ^ u) sub
      rw [sum_image hi, eq] at le
      have e := sum_erase_add (range n) (fun u => 2 ^ u) hj
      rw [sum_pow_two_range n] at e
      have : 0 < 2 ^ j := by positivity
      omega
    have size := congrArg Finset.card full
    rw [card_image_of_injOn hi, card_range] at size
    exact ⟨size, hi⟩
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨i, hi, j, hj, same, ne⟩ := hi
  let g := Function.update f i (f i + 1)
  have mem : i ∈ s.erase j := mem_erase.mpr ⟨ne, hi⟩
  have dec := card_erase_add_one (show j ∈ s from hj)
  have smaller : (∑ u ∈ s.erase j, 2 ^ (g u)) = 2 ^ n - 1 := by
    have e₁ := sum_erase_add s (fun u => 2 ^ (f u)) (show j ∈ s from hj)
    have e₂ := sum_erase_add (s.erase j) (fun u => 2 ^ (f u)) mem
    have e₃ := sum_erase_add (s.erase j) (fun u => 2 ^ (g u)) mem
    have rest : (∑ u ∈ (s.erase j).erase i, 2 ^ (g u)) =
        ∑ u ∈ (s.erase j).erase i, 2 ^ (f u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [show g u = f u from Function.update_of_ne (mem_erase.mp hu).1 _ _]
    rw [rest, show g i = f i + 1 by simp [g], pow_succ] at e₃
    rw [← same] at e₁
    omega
  have impossible := (no_carry_n n (s.erase j) g (by omega) smaller).1
  omega
termination_by s.card
decreasing_by omega

private lemma coefficient_n (n : ℕ) (w : (Fin n → Fin n) → ℕ) :
    (∑ f ∈ univ.filter (fun f : Fin n → Fin n => (∑ i, 2 ^ (f i).val) = 2 ^ n - 1), w f)
      = ∑ σ : Equiv.Perm (Fin n), w σ := by
  symm
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Equiv.sum_comp σ (fun j : Fin n => (2 : ℕ) ^ j.val),
      Fin.sum_univ_eq_sum_range (fun j => (2 : ℕ) ^ j), sum_pow_two_range n]
  · intro σ _ τ _ eq
    exact Equiv.ext fun i => congrFun eq i
  · intro f hf
    have eq := (mem_filter.mp hf).2
    have hj := (no_carry_n n univ (fun i => (f i).val) (by simp) eq).2
    have inj : Function.Injective f :=
      fun {a b} h => hj (mem_univ a) (mem_univ b) (congrArg Fin.val h)
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩
    exact ⟨Equiv.ofBijective f bij, mem_univ _, rfl⟩

private lemma read_permanent_n (n : ℕ) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (A : Fin n → Fin n → ℕ) (row : ∀ i, ∑ j, A i j = 3) :
    ((∏ i, ∑ j, A i j * (2 ^ 16) ^ (2 ^ j.val)) >>> (16 * (2 ^ n - 1))) % 65536 =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  let b : ℕ := 2 ^ 16
  let w := fun f : Fin n → Fin n => ∏ i, A i (f i)
  let score := fun f : Fin n → Fin n => ∑ i, (2 : ℕ) ^ (f i).val
  have mass : (∑ f, w f) < b := by
    have total := Fintype.prod_sum (fun i j : Fin n => A i j)
    rw [show (∑ f, w f) = _ from total.symm]
    simp only [row, prod_const, card_univ, Fintype.card_fin]
    calc 3 ^ n ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hn10
      _ < 2 ^ 16 := by decide
  have pack : (∏ i, ∑ j, A i j * b ^ (2 ^ j.val)) =
      ∑ f : Fin n → Fin n, w f * b ^ (score f) := by
    rw [Fintype.prod_sum (fun i j : Fin n => A i j * b ^ (2 ^ j.val))]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have shift (u r : ℕ) : u >>> (16 * r) = u / b ^ r := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul]
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have hk : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  rw [shift, show (65536 : ℕ) = b by rfl]
  change ((∏ i, ∑ j, A i j * b ^ (2 ^ j.val)) / b ^ (2 ^ n - 1)) % b = ∑ σ : Equiv.Perm (Fin n), w σ
  have move (u v r : ℕ) (e : u = v) : u / b ^ r % b = v / b ^ r % b := by rw [e]
  refine (move _ _ (2 ^ n - 1) pack).trans ?_
  rw [hk]
  refine (digit_of_sum univ w score b (2 ^ n - 2) mass).trans ?_
  rw [← hk]
  exact coefficient_n n w

/-! ## Part 3: Cubic matrices, cuts, and permutations -/

private def IsCubic {n : ℕ} (A : Fin n → Fin n → ℕ) : Prop :=
  (∀ i j, A i j ≤ 1) ∧ (∀ i, ∑ j, A i j = 3) ∧ (∀ j, ∑ i, A i j = 3)

private def NoCut {n : ℕ} (A : Fin n → Fin n → ℕ) : Prop :=
  ∀ s t : Finset (Fin n), 1 ≤ s.card → s.card < n → s.card = t.card →
    ∃ i ∈ s, ∃ j ∉ t, A i j = 1

private lemma isCubic_relabel {n : ℕ} {A : Fin n → Fin n → ℕ} (h : IsCubic A)
    (ρ τ : Equiv.Perm (Fin n)) : IsCubic (fun i j => A (ρ i) (τ j)) :=
  ⟨fun i j => h.1 (ρ i) (τ j),
   fun i => (Equiv.sum_comp τ (A (ρ i))).trans (h.2.1 (ρ i)),
   fun j => (Equiv.sum_comp ρ (fun i => A i (τ j))).trans (h.2.2 (τ j))⟩

private lemma isCubic_turn {n : ℕ} {A : Fin n → Fin n → ℕ} (h : IsCubic A) :
    IsCubic (fun i j => A j i) :=
  ⟨fun i j => h.1 j i, h.2.2, h.2.1⟩

private lemma noCut_relabel {n : ℕ} {A : Fin n → Fin n → ℕ} (h : NoCut A)
    (ρ τ : Equiv.Perm (Fin n)) : NoCut (fun i j => A (ρ i) (τ j)) := by
  intro s t h1 hlt hcard
  have h1' : 1 ≤ (s.map ρ.toEmbedding).card := by simpa using h1
  have hlt' : (s.map ρ.toEmbedding).card < n := by simpa using hlt
  have hcard' : (s.map ρ.toEmbedding).card = (t.map τ.toEmbedding).card := by simpa using hcard
  obtain ⟨i', hi', j', hj', hA⟩ := h (s.map ρ.toEmbedding) (t.map τ.toEmbedding) h1' hlt' hcard'
  rw [mem_map] at hi'
  obtain ⟨i, hi, rfl⟩ := hi'
  refine ⟨i, hi, τ.symm j', ?_, by simpa using hA⟩
  intro hmem
  exact hj' (mem_map.mpr ⟨τ.symm j', hmem, by simp⟩)

private lemma noCut_turn {n : ℕ} {A : Fin n → Fin n → ℕ} (h : NoCut A) :
    NoCut (fun i j => A j i) := by
  intro s t h1 hlt hcard
  have htc : tᶜ.card = n - t.card := by rw [card_compl, Fintype.card_fin]
  have hsc : sᶜ.card = n - s.card := by rw [card_compl, Fintype.card_fin]
  obtain ⟨j, hj, i, hi, hA⟩ := h tᶜ sᶜ (by omega) (by omega) (by omega)
  exact ⟨i, by simpa using hi, j, by simpa using hj, hA⟩

private lemma split_indices_n {n k : ℕ} (s : Finset (Fin n)) (size : s.card = k) :
    ∃ e : (Fin k ⊕ Fin (n - k)) ≃ Fin n,
      (∀ i, e (.inl i) ∈ s) ∧ ∀ j, e (.inr j) ∉ s := by
  let P := fun i => i ∈ s
  have ok : Fintype.card {i // P i} = k := by
    change Fintype.card ↥s = k
    rw [Fintype.card_coe, size]
  have rest : Fintype.card {i // ¬P i} = n - k := by
    rw [Fintype.card_subtype_compl, ok, Fintype.card_fin]
  let a := (Fintype.equivFinOfCardEq ok).symm
  let b := (Fintype.equivFinOfCardEq rest).symm
  exact ⟨(Equiv.sumCongr a b).trans (Equiv.sumCompl P),
    fun i => (a i).property, fun j => (b j).property⟩

private lemma cut_card_ge_three {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (s t : Finset (Fin n)) (h1 : 1 ≤ s.card) (hlt : s.card < n) (hcard : s.card = t.card)
    (hcut : ∀ i ∈ s, ∀ j ∉ t, A i j = 0) : 3 ≤ s.card ∧ 3 ≤ n - s.card := by
  constructor
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hr := hA.2.1 i
    have hsplit : ∑ j : Fin n, A i j = (∑ j ∈ t, A i j) + ∑ j ∈ tᶜ, A i j :=
      (Finset.sum_add_sum_compl t (A i)).symm
    have hz : ∑ j ∈ tᶜ, A i j = 0 :=
      Finset.sum_eq_zero fun j hj => hcut i hi j (mem_compl.mp hj)
    have hle : ∑ j ∈ t, A i j ≤ ∑ _j ∈ t, 1 := Finset.sum_le_sum fun j _ => hA.1 i j
    simp only [sum_const, smul_eq_mul, mul_one] at hle
    omega
  · have htc : tᶜ.card = n - t.card := by rw [card_compl, Fintype.card_fin]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < tᶜ.card)
    have hj' : j ∉ t := mem_compl.mp hj
    have hc := hA.2.2 j
    have hsplit : ∑ i : Fin n, A i j = (∑ i ∈ s, A i j) + ∑ i ∈ sᶜ, A i j :=
      (Finset.sum_add_sum_compl s (fun i => A i j)).symm
    have hz : ∑ i ∈ s, A i j = 0 :=
      Finset.sum_eq_zero fun i hi => hcut i hi j hj'
    have hle : ∑ i ∈ sᶜ, A i j ≤ ∑ _i ∈ sᶜ, 1 := Finset.sum_le_sum fun i _ => hA.1 i j
    simp only [sum_const, smul_eq_mul, mul_one, card_compl, Fintype.card_fin] at hle
    omega

private lemma split_reduction {n : ℕ} (hn10 : n ≤ 10)
    (ih : ∀ m < n, 3 ≤ m → ∀ B : Fin m → Fin m → ℕ, IsCubic B →
      (∑ σ : Equiv.Perm (Fin m), ∏ i, B i (σ i)) ∈ values m)
    {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (s t : Finset (Fin n)) (h1 : 1 ≤ s.card) (hlt : s.card < n) (hcard : s.card = t.card)
    (hcut : ∀ i ∈ s, ∀ j ∉ t, A i j ≠ 1) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ∈ values n := by
  have hcut0 : ∀ i ∈ s, ∀ j ∉ t, A i j = 0 := fun i hi j hj => by
    have := hA.1 i j; have := hcut i hi j hj; omega
  obtain ⟨hs3, hns3⟩ := cut_card_ge_three hA s t h1 hlt hcard hcut0
  let k := s.card
  obtain ⟨ρ, rs, _⟩ := split_indices_n (k := k) s rfl
  obtain ⟨τ, _, tc⟩ := split_indices_n (k := k) t hcard.symm
  let M := fun i j => A (ρ i) (τ j)
  have rows (i) : ∑ j, M i j = 3 := (Equiv.sum_comp τ (A (ρ i))).trans (hA.2.1 _)
  have cols (j) : ∑ i, M i j = 3 := (Equiv.sum_comp ρ (fun u => A u (τ j))).trans (hA.2.2 _)
  have cut (i : Fin k) (j : Fin (n - k)) : M (.inl i) (.inr j) = 0 := hcut0 _ (rs i) _ (tc j)
  obtain ⟨r₁, c₁, r₂, c₂⟩ := inherit_lines M rows cols cut
  have hlow := ih k (by omega) (by omega) (fun i j => M (.inl i) (.inl j))
    ⟨fun i j => hA.1 _ _, r₁, c₁⟩
  have hhigh := ih (n - k) (by omega) (by omega) (fun i j => M (.inr i) (.inr j))
    ⟨fun i j => hA.1 _ _, r₂, c₂⟩
  have heq := (relabel A ρ τ).symm.trans (block_product M cut)
  rw [heq]
  have hsum : k + (n - k) = n := by omega
  rw [← hsum]
  exact factor_values_small k (n - k) hs3 hns3 (by omega) _ _ hlow hhigh

/-! ## Part 4: Elementary list and permutation helpers -/

private lemma getD_set_eq : ∀ (l : List ℕ) (i v : ℕ), i < l.length → (l.set i v).getD i 0 = v
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, _ => rfl
  | _ :: tl, i + 1, v, h => getD_set_eq tl i v (by simpa using h)

private lemma getD_set_ne : ∀ (l : List ℕ) (i j v : ℕ), i ≠ j → (l.set i v).getD j 0 = l.getD j 0
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, h => absurd rfl h
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: tl, i + 1, j + 1, v, h => getD_set_ne tl i j v (by omega)

private lemma getD_replicate : ∀ (n i : ℕ), (List.replicate n 0).getD i 0 = 0
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, i + 1 => getD_replicate n i

private lemma getElem_eq_getD : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l[i] = l.getD i 0
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: tl, i + 1, h => getElem_eq_getD tl i (by simpa using h)

private lemma drop_drop_add {α : Type} : ∀ (a b : ℕ) (l : List α), (l.drop a).drop b = l.drop (a + b)
  | 0, _, _ => by simp
  | a + 1, b, [] => by simp
  | a + 1, b, _ :: xs => by
    simp only [List.drop_succ_cons, Nat.succ_add]
    exact drop_drop_add a b xs

private lemma all_take_drop {α : Type} (f : α → Bool) (l : List α) (k : ℕ)
    (h1 : (l.take k).all f = true) (h2 : (l.drop k).all f = true) :
    l.all f = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]
  rfl

private lemma all_drop_split {α : Type} (f : α → Bool) (l : List α) (a k : ℕ)
    (h1 : ((l.drop a).take k).all f = true)
    (h2 : (l.drop (a + k)).all f = true) :
    (l.drop a).all f = true := by
  refine all_take_drop f (l.drop a) k h1 ?_
  rw [drop_drop_add]
  exact h2

private lemma all_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → Bool) :
    (l.flatMap f).all g = l.all (fun x => (f x).all g) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.all_append, ih]

private lemma exists_perm_of_inj {n : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ n) (f : Fin k → Fin n), Function.Injective f →
      ∃ σ : Equiv.Perm (Fin n), ∀ (i : Fin k), σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = f i
  | 0, _, _, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, hk, f, hf => by
    have hf' : Function.Injective (fun i : Fin k => f i.castSucc) :=
      fun a b h => Fin.castSucc_injective k (hf h)
    obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_inj k (by omega) (fun i => f i.castSucc) hf'
    let u : Fin n := σ₀.symm (f ⟨k, Nat.lt_succ_self k⟩)
    have hu : k ≤ u.val := by
      by_contra hlt
      have heq := hσ₀ ⟨u.val, by omega⟩
      have hu_eq : (⟨u.val, lt_of_lt_of_le (show u.val < k by omega) (show k ≤ n by omega)⟩ : Fin n) = u := Fin.ext rfl
      rw [hu_eq, Equiv.apply_symm_apply] at heq
      have hinj := hf heq
      have : (⟨u.val, by omega⟩ : Fin (k + 1)).val = k := congrArg Fin.val hinj
      (try dsimp at this); omega
    refine ⟨(Equiv.swap ⟨k, by omega⟩ u).trans σ₀, fun i => ?_⟩
    by_cases hi : i.val < k
    · have hne1 : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ ⟨k, by omega⟩ := by
        intro h; have := congrArg Fin.val h; (try dsimp at this); omega
      have hne2 : (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin n) ≠ u := by
        intro h; have := congrArg Fin.val h; (try dsimp at this); omega
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact hσ₀ ⟨i.val, hi⟩
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by omega)
      subst hik
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, u, Equiv.apply_symm_apply]

/-! ## Part 5: Binary history uniqueness and left-alignment lemma -/

private def bitSum (r : ℕ) (u : ℕ → ℕ) : ℕ := ∑ k ∈ range r, u k * 2 ^ k

private lemma bitSum_lt (r : ℕ) (u : ℕ → ℕ) (hu : ∀ k < r, u k ≤ 1) : bitSum r u < 2 ^ r := by
  induction r with
  | zero => simp [bitSum]
  | succ m ih =>
    unfold bitSum
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun k hk => hu k (by omega))
    have h2 := hu m (Nat.lt_succ_self m)
    unfold bitSum at h1
    have h3 : u m * 2 ^ m ≤ 2 ^ m := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h | h <;> simp [h]
    omega

private lemma bitSum_inj (r : ℕ) (u v : ℕ → ℕ)
    (hu : ∀ k < r, u k ≤ 1) (hv : ∀ k < r, v k ≤ 1)
    (heq : bitSum r u = bitSum r v) : ∀ k < r, u k = v k := by
  induction r with
  | zero => intro k hk; omega
  | succ m ih =>
    unfold bitSum at heq
    rw [sum_range_succ, sum_range_succ] at heq
    have hlu := bitSum_lt m u (fun k hk => hu k (by omega))
    have hlv := bitSum_lt m v (fun k hk => hv k (by omega))
    unfold bitSum at hlu hlv
    have hum := hu m (Nat.lt_succ_self m)
    have hvm := hv m (Nat.lt_succ_self m)
    have hlast : u m = v m ∧ (∑ k ∈ range m, u k * 2 ^ k) = ∑ k ∈ range m, v k * 2 ^ k := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hum with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hvm with h2 | h2 <;>
        simp [h1, h2] at heq ⊢ <;> omega
    intro k hk
    by_cases hkm : k < m
    · exact ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega)) hlast.2 k hkm
    · have : k = m := by omega
      subst this
      exact hlast.1

private lemma sum_fin_lt_eq_bitSum {n r : ℕ} (hr : r ≤ n) (f : Fin n → ℕ) :
    (∑ i : Fin n, if i.val < r then f i * 2 ^ i.val else 0) =
      bitSum r (fun k => if hk : k < n then f ⟨k, hk⟩ else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if hk : k < n then (if k < r then f ⟨k, hk⟩ * 2 ^ k else 0) else 0)]
  unfold bitSum
  rw [← Finset.sum_subset (Finset.range_mono hr)]
  · refine sum_congr rfl fun k hk => ?_
    have hkr : k < r := mem_range.mp hk
    have hkn : k < n := lt_of_lt_of_le hkr hr
    simp [hkr, hkn]
  · intro k hk hnot
    have hge : ¬(k < r) := by simpa [mem_range] using hnot
    by_cases hkn : k < n <;> simp [hkn, hge]

private lemma hist_eq_imp_entries_eq {n r : ℕ} (hr : r ≤ n) {A : Fin n → Fin n → ℕ}
    (hbit : ∀ i j, A i j ≤ 1) {j₁ j₂ : Fin n}
    (heq : (∑ i : Fin n, if i.val < r then A i j₁ * 2 ^ i.val else 0) =
           (∑ i : Fin n, if i.val < r then A i j₂ * 2 ^ i.val else 0)) :
    ∀ i : Fin n, i.val < r → A i j₁ = A i j₂ := by
  rw [sum_fin_lt_eq_bitSum hr, sum_fin_lt_eq_bitSum hr] at heq
  have hinj := bitSum_inj r
    (fun k => if hk : k < n then A ⟨k, hk⟩ j₁ else 0)
    (fun k => if hk : k < n then A ⟨k, hk⟩ j₂ else 0)
    (fun k _ => by split_ifs; exact hbit _ _; omega)
    (fun k _ => by split_ifs; exact hbit _ _; omega) heq
  intro i hi
  have h := hinj i.val hi
  simpa [i.isLt] using h

private lemma left_align {n : ℕ} (h : Fin n → ℕ) (cstar : Fin n)
    (hcmin : ∀ j : Fin n, h j = h cstar → cstar.val ≤ j.val)
    (S : Finset (Fin n)) (hcS : cstar ∈ S) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ j, h (τ j) = h j) ∧
      τ cstar = cstar ∧
      (∀ j₁ j₂ : Fin n, j₁.val < j₂.val → h j₁ = h j₂ → τ j₂ ∈ S → τ j₁ ∈ S) := by
  let P : Finset (Equiv.Perm (Fin n)) :=
    univ.filter fun τ => (∀ j, h (τ j) = h j) ∧ τ cstar = cstar
  have hne : P.Nonempty := ⟨Equiv.refl _, mem_filter.mpr ⟨mem_univ _, fun _ => rfl, rfl⟩⟩
  let score (τ : Equiv.Perm (Fin n)) : ℕ := ∑ j ∈ univ.filter (fun j => τ j ∈ S), j.val
  obtain ⟨τ, hτP, hmin⟩ := P.exists_min_image score hne
  obtain ⟨_, hτh, hτc⟩ := mem_filter.mp hτP
  refine ⟨τ, hτh, hτc, ?_⟩
  intro j₁ j₂ hlt hh h2
  by_contra h1
  have hne_c1 : j₁ ≠ cstar := by
    intro heq; subst heq; exact h1 (by rw [hτc]; exact hcS)
  have hne_c2 : j₂ ≠ cstar := by
    intro heq; subst heq
    have := hcmin j₁ hh
    omega
  have hne12 : j₁ ≠ j₂ := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
  let sw := Equiv.swap j₁ j₂
  let τ' := sw.trans τ
  have hτ'P : τ' ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _, fun j => ?_, ?_⟩
    · simp only [τ', Equiv.trans_apply, hτh, sw]
      by_cases h1j : j = j₁
      · subst h1j; simp [hh]
      · by_cases h2j : j = j₂
        · subst h2j; simp [hh]
        · simp [Equiv.swap_apply_of_ne_of_ne h1j h2j]
    · simp only [τ', Equiv.trans_apply, sw, Equiv.swap_apply_of_ne_of_ne hne_c1.symm hne_c2.symm, hτc]
  have hle := hmin τ' hτ'P
  let Aset := univ.filter (fun j => τ j ∈ S)
  let Bset := univ.filter (fun j => τ' j ∈ S)
  have hj2A : j₂ ∈ Aset := mem_filter.mpr ⟨mem_univ _, h2⟩
  have hj1A : j₁ ∉ Aset := by simp [Aset, h1]
  have hB_eq : Bset = insert j₁ (Aset.erase j₂) := by
    ext j
    simp only [Bset, Aset, mem_filter, mem_univ, true_and, mem_insert, mem_erase, τ', Equiv.trans_apply, sw]
    by_cases h1j : j = j₁
    · subst h1j; simp [h2]
    · by_cases h2j : j = j₂
      · subst h2j; simp [h1, hne12.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne h1j h2j, h1j, h2j]
  have hj1_not_erase : j₁ ∉ Aset.erase j₂ := fun hm => hj1A (mem_erase.mp hm).2
  have hsumB : score τ' = j₁.val + ∑ j ∈ Aset.erase j₂, j.val := by
    change ∑ j ∈ Bset, j.val = _
    rw [hB_eq, sum_insert hj1_not_erase]
  have hsumA : j₂.val + ∑ j ∈ Aset.erase j₂, j.val = score τ :=
    sum_erase_add Aset (fun j => j.val) hj2A
  omega

/-! ## Part 6: Computable canonical DFS checker -/

private structure State where
  hist : List ℕ
  deg : List ℕ
  prevRows : List (ℕ × ℕ × ℕ)
  p : ℕ
  pb : Option (List ℕ × ℕ × ℕ)

private def setBit3 (l : List ℕ) (r a b c : ℕ) : List ℕ :=
  let bit := 2 ^ r
  let l1 := l.set a (l.getD a 0 + bit)
  let l2 := l1.set b (l1.getD b 0 + bit)
  l2.set c (l2.getD c 0 + bit)

private def inc3 (l : List ℕ) (a b c : ℕ) : List ℕ :=
  let l1 := l.set a (l.getD a 0 + 1)
  let l2 := l1.set b (l1.getD b 0 + 1)
  l2.set c (l2.getD c 0 + 1)

private def stepKronecker (p a b c : ℕ) : ℕ :=
  (p <<< (16 * 2 ^ a)) + (p <<< (16 * 2 ^ b)) + (p <<< (16 * 2 ^ c))

private def overlap3 (a b c x y z : ℕ) : ℕ :=
  (if a == x || a == y || a == z then 1 else 0) +
  (if b == x || b == y || b == z then 1 else 0) +
  (if c == x || c == y || c == z then 1 else 0)

private def findFirstEq : List ℕ → ℕ → ℕ → Option ℕ
  | [], _, _ => none
  | x :: xs, t, i => if x == t then some i else findFirstEq xs t (i + 1)

private def noDupCol (n : ℕ) (nh nd : List ℕ) (cstar j1 j2 : ℕ) : Bool :=
  [cstar, j1, j2].all fun j =>
    if nd.getD j 0 == 3 then
      (List.range n).all fun k => k == j || nd.getD k 0 != 3 || nh.getD k 0 != nh.getD j 0
    else true

private def pairOk (n mode r rem cstar : ℕ) (st : State) (j1 j2 : ℕ) : Bool :=
  j2 != cstar &&
  decide (st.deg.getD j2 0 < 3) &&
  (List.range j2).all (fun k => k == cstar || k == j1 || st.hist.getD k 0 != st.hist.getD j2 0) &&
  (List.range n).all (fun k => k == cstar || k == j1 || k == j2 || 3 - st.deg.getD k 0 != rem) &&
  (if mode == 2 && r == 2 then !((j1 == 3 || j2 == 3) && j1 != 2 && j2 != 2) else true) &&
  (if mode == 2 && r == 3 then
    match st.prevRows with
    | (a2, b2, c2) :: _ =>
      let ov2 := (if a2 == 2 || b2 == 2 || c2 == 2 then 1 else 0) +
                 (if a2 == 3 || b2 == 3 || c2 == 3 then 1 else 0)
      let ov3 := (if j1 == 2 || j2 == 2 then 1 else 0) +
                 (if j1 == 3 || j2 == 3 then 1 else 0)
      decide (ov3 ≤ ov2)
    | [] => true
   else true) &&
  (match st.pb with
   | none => true
   | some (ph, slo, shi) =>
     let a := ph.getD j1 0
     let b := ph.getD j2 0
     let clo := min a b
     let chi := max a b
     decide (slo < clo) || (slo == clo && decide (shi ≤ chi))) &&
  (if mode == 2 then st.prevRows.all (fun t => decide (overlap3 cstar j1 j2 t.1 t.2.1 t.2.2 < 3))
   else if mode == 1 then st.prevRows.all (fun t => decide (overlap3 cstar j1 j2 t.1 t.2.1 t.2.2 < 2))
   else true)

private def stepChildren (n mode r rem : ℕ) (st : State) : List State :=
  if !(st.deg.all (fun d => decide (3 - d ≤ rem))) then []
  else
    let pick : Option (ℕ × Bool) :=
      match findFirstEq st.deg 2 0 with
      | some c => some (c, false)
      | none =>
        match findFirstEq st.deg 1 0 with
        | some c => some (c, true)
        | none => none
    match pick with
    | none => []
    | some (cstar, isDeg1) =>
      (List.range n).flatMap fun j1 =>
        if j1 == cstar || decide (st.deg.getD j1 0 ≥ 3) ||
           !((List.range j1).all (fun k => k == cstar || st.hist.getD k 0 != st.hist.getD j1 0))
        then []
        else
          (List.range' (j1 + 1) (n - (j1 + 1))).flatMap fun j2 =>
            if !(pairOk n mode r rem cstar st j1 j2) then []
            else
              let nh := setBit3 st.hist r cstar j1 j2
              let nd := inc3 st.deg cstar j1 j2
              if decide (mode ≤ 2) && !(noDupCol n nh nd cstar j1 j2) then []
              else
                let np := stepKronecker st.p cstar j1 j2
                let npb :=
                  if isDeg1 then
                    let a := st.hist.getD j1 0
                    let b := st.hist.getD j2 0
                    some (st.hist, min a b, max a b)
                  else none
                [⟨nh, nd, (cstar, j1, j2) :: st.prevRows, np, npb⟩]

private def dfs (n mode : ℕ) : ℕ → State → Bool
  | 0, st =>
    let v := (st.p >>> (16 * (2 ^ n - 1))) % 65536
    (valMask n).testBit v
  | rem + 1, st =>
    (stepChildren n mode (n - (rem + 1)) (rem + 1) st).all (dfs n mode rem)

private def expandOnce (n mode rem : ℕ) (states : List State) : List State :=
  states.flatMap fun st => stepChildren n mode (n - rem) rem st

private lemma dfs_expandOnce (n mode rem : ℕ) (states : List State) :
    states.all (dfs n mode (rem + 1)) = (expandOnce n mode (rem + 1) states).all (dfs n mode rem) := by
  unfold expandOnce
  rw [all_flatMap]
  rfl

private def mkInit (n : ℕ) (rows : List (ℕ × ℕ × ℕ)) : State :=
  let rec go (r : ℕ) (st : State) : List (ℕ × ℕ × ℕ) → State
    | [] => st
    | (a, b, c) :: rest =>
      go (r + 1)
        ⟨setBit3 st.hist r a b c, inc3 st.deg a b c, (a, b, c) :: st.prevRows,
         stepKronecker st.p a b c, none⟩
        rest
  go 0 ⟨List.replicate n 0, List.replicate n 0, [], 1, none⟩ rows

private def initC3 (n : ℕ) : State := mkInit n [(0, 1, 2), (0, 1, 2)]
private def initC2 (n : ℕ) : State := mkInit n [(0, 1, 2), (0, 1, 3)]
private def initC1 (n : ℕ) : State := mkInit n [(0, 1, 2), (0, 3, 4), (0, 5, 6)]

/-! ## Part 7: Soundness of `findFirstEq`, `setBit3`, `inc3`, `stepKronecker`, `overlap3` -/

private lemma findFirstEq_some_aux :
    ∀ (l : List ℕ) (t idx j : ℕ), findFirstEq l t idx = some j →
      idx ≤ j ∧ j - idx < l.length ∧ l.getD (j - idx) 0 = t ∧
      ∀ k, idx ≤ k → k < j → l.getD (k - idx) 0 ≠ t
  | [], _, _, _, h => by simp [findFirstEq] at h
  | x :: xs, t, idx, j, h => by
    simp only [findFirstEq] at h
    split_ifs at h with hxt
    · injection h with hji
      subst hji
      refine ⟨le_refl _, by simp, by simpa using (beq_iff_eq.mp hxt), fun k h1 h2 => by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := findFirstEq_some_aux xs t (idx + 1) j h
      have hne : x ≠ t := fun heq => hxt (beq_iff_eq.mpr heq)
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
        rw [hsub]; exact h3
      · intro k hk1 hk2
        by_cases hke : k = idx
        · subst hke; simpa using hne
        · have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
          rw [hsub]; exact h4 k (by omega) hk2

private lemma findFirstEq_some (l : List ℕ) (t j : ℕ) (h : findFirstEq l t 0 = some j) :
    j < l.length ∧ l.getD j 0 = t ∧ ∀ k < j, l.getD k 0 ≠ t := by
  obtain ⟨_, h1, h2, h3⟩ := findFirstEq_some_aux l t 0 j h
  exact ⟨by simpa using h1, by simpa using h2, fun k hk => by simpa using h3 k (Nat.zero_le _) hk⟩

private lemma findFirstEq_none_aux :
    ∀ (l : List ℕ) (t idx : ℕ), findFirstEq l t idx = none →
      ∀ k < l.length, l.getD k 0 ≠ t
  | [], _, _, _, k, hk => by simp at hk
  | x :: xs, t, idx, h, k, hk => by
    simp only [findFirstEq] at h
    split_ifs at h with hxt
    · simp at h
    · cases k with
      | zero => simpa using (fun heq => hxt (beq_iff_eq.mpr heq))
      | succ m => exact findFirstEq_none_aux xs t (idx + 1) h m (by simpa using hk)

private lemma setBit3_length (l : List ℕ) (r a b c : ℕ) :
    (setBit3 l r a b c).length = l.length := by
  simp [setBit3]

private lemma inc3_length (l : List ℕ) (a b c : ℕ) :
    (inc3 l a b c).length = l.length := by
  simp [inc3]

private lemma getD_setBit3 (l : List ℕ) (r a b c j : ℕ)
    (ha : a < l.length) (hb : b < l.length) (hc : c < l.length)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (setBit3 l r a b c).getD j 0 =
      l.getD j 0 + (if j = a ∨ j = b ∨ j = c then 2 ^ r else 0) := by
  unfold setBit3
  dsimp only
  by_cases hjc : j = c
  · subst hjc
    rw [getD_set_eq _ _ _ (by simp [hc]), getD_set_ne _ _ _ _ hbc, getD_set_ne _ _ _ _ hac]
    simp
  · rw [getD_set_ne _ _ _ _ (Ne.symm hjc)]
    by_cases hjb : j = b
    · subst hjb
      rw [getD_set_eq _ _ _ (by simp [hb]), getD_set_ne _ _ _ _ hab]
      simp
    · rw [getD_set_ne _ _ _ _ (Ne.symm hjb)]
      by_cases hja : j = a
      · subst hja
        rw [getD_set_eq _ _ _ ha]
        simp
      · rw [getD_set_ne _ _ _ _ (Ne.symm hja)]
        simp [hja, hjb, hjc]

private lemma getD_inc3 (l : List ℕ) (a b c j : ℕ)
    (ha : a < l.length) (hb : b < l.length) (hc : c < l.length)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (inc3 l a b c).getD j 0 =
      l.getD j 0 + (if j = a ∨ j = b ∨ j = c then 1 else 0) := by
  unfold inc3
  dsimp only
  by_cases hjc : j = c
  · subst hjc
    rw [getD_set_eq _ _ _ (by simp [hc]), getD_set_ne _ _ _ _ hbc, getD_set_ne _ _ _ _ hac]
    simp
  · rw [getD_set_ne _ _ _ _ (Ne.symm hjc)]
    by_cases hjb : j = b
    · subst hjb
      rw [getD_set_eq _ _ _ (by simp [hb]), getD_set_ne _ _ _ _ hab]
      simp
    · rw [getD_set_ne _ _ _ _ (Ne.symm hjb)]
      by_cases hja : j = a
      · subst hja
        rw [getD_set_eq _ _ _ ha]
        simp
      · rw [getD_set_ne _ _ _ _ (Ne.symm hja)]
        simp [hja, hjb, hjc]

private lemma stepKronecker_eq (p a b c : ℕ) :
    stepKronecker p a b c = p * ((2 ^ 16) ^ (2 ^ a) + (2 ^ 16) ^ (2 ^ b) + (2 ^ 16) ^ (2 ^ c)) := by
  unfold stepKronecker
  simp only [Nat.shiftLeft_eq, pow_mul, mul_add]

private lemma sum_three_cols {n : ℕ} (r : Fin n → ℕ) (hbit : ∀ j, r j ≤ 1)
    (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hspec : ∀ j, r j = 1 ↔ j = a ∨ j = b ∨ j = c) (w : Fin n → ℕ) :
    (∑ j : Fin n, r j * w j) = w a + w b + w c := by
  have hfn : ∀ j : Fin n, r j * w j =
      (if j = a then w j else 0) + (if j = b then w j else 0) + (if j = c then w j else 0) := by
    intro j
    by_cases h1 : j = a
    · subst h1
      have hrv : r j = 1 := (hspec j).mpr (Or.inl rfl)
      simp [hrv, hab, hac]
    · by_cases h2 : j = b
      · subst h2
        have hrv : r j = 1 := (hspec j).mpr (Or.inr (Or.inl rfl))
        simp [hrv, h1, hbc]
      · by_cases h3 : j = c
        · subst h3
          have hrv : r j = 1 := (hspec j).mpr (Or.inr (Or.inr rfl))
          simp [hrv, h1, h2]
        · have hne : r j ≠ 1 := fun h => by rcases (hspec j).mp h with h | h | h <;> contradiction
          have hrv : r j = 0 := by have := hbit j; omega
          simp [hrv, h1, h2, h3]
  simp_rw [hfn]
  rw [sum_add_distrib, sum_add_distrib]
  simp

private lemma overlap3_eq_sum {n : ℕ} (r₁ r₂ : Fin n → ℕ)
    (hb1 : ∀ j, r₁ j ≤ 1) (hb2 : ∀ j, r₂ j ≤ 1)
    (a b c x y z : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ∀ j, r₁ j = 1 ↔ j = a ∨ j = b ∨ j = c)
    (h2 : ∀ j, r₂ j = 1 ↔ j = x ∨ j = y ∨ j = z) :
    overlap3 a.val b.val c.val x.val y.val z.val = ∑ j : Fin n, r₁ j * r₂ j := by
  rw [sum_three_cols r₁ hb1 a b c hab hac hbc h1 r₂]
  have hv (u : Fin n) : r₂ u = if u.val == x.val || u.val == y.val || u.val == z.val then 1 else 0 := by
    by_cases hm : u = x ∨ u = y ∨ u = z
    · have hru : r₂ u = 1 := (h2 u).mpr hm
      have hcond : (u.val == x.val || u.val == y.val || u.val == z.val) = true := by
        rcases hm with rfl | rfl | rfl <;> simp
      rw [hru, hcond]; rfl
    · have hru : r₂ u = 0 := by
        have := hb2 u; have : r₂ u ≠ 1 := fun h => hm ((h2 u).mp h); omega
      have hcond : (u.val == x.val || u.val == y.val || u.val == z.val) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨⟨fun h => hm (Or.inl (Fin.ext h)), fun h => hm (Or.inr (Or.inl (Fin.ext h)))⟩,
               fun h => hm (Or.inr (Or.inr (Fin.ext h)))⟩
      rw [hru, hcond]; rfl
  unfold overlap3
  rw [hv a, hv b, hv c]

/-! ## Part 8: Main DFS soundness invariant and induction -/

private def IsRowTriple {n : ℕ} (A : Fin n → Fin n → ℕ) (i : Fin n) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
  ∀ j : Fin n, A i j = 1 ↔ j.val = t.1 ∨ j.val = t.2.1 ∨ j.val = t.2.2

private def ModeCond (n mode : ℕ) (A : Fin n → Fin n → ℕ) : Prop :=
  if mode = 2 then
    (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∑ j, A i₁ j * A i₂ j < 3) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∃ i : Fin n, A i j₁ ≠ A i j₂)
  else if mode = 1 then
    (∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∑ j, A i₁ j * A i₂ j < 2) ∧
    (∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∃ i : Fin n, A i j₁ ≠ A i j₂)
  else True

private lemma modeCond_relabel {n mode : ℕ} {A : Fin n → Fin n → ℕ}
    (h : ModeCond n mode A) (ρ τ : Equiv.Perm (Fin n)) :
    ModeCond n mode (fun i j => A (ρ i) (τ j)) := by
  unfold ModeCond at h ⊢
  split_ifs with h2 h1
  · refine ⟨fun i₁ i₂ hne => ?_, fun j₁ j₂ hne => ?_⟩
    · rw [Equiv.sum_comp τ (fun j => A (ρ i₁) j * A (ρ i₂) j)]
      exact h.1 (ρ i₁) (ρ i₂) (fun e => hne (ρ.injective e))
    · obtain ⟨i, hi⟩ := h.2 (τ j₁) (τ j₂) (fun e => hne (τ.injective e))
      exact ⟨ρ.symm i, by simpa using hi⟩
  · refine ⟨fun i₁ i₂ hne => ?_, fun j₁ j₂ hne => ?_⟩
    · rw [Equiv.sum_comp τ (fun j => A (ρ i₁) j * A (ρ i₂) j)]
      exact h.1 (ρ i₁) (ρ i₂) (fun e => hne (ρ.injective e))
    · obtain ⟨i, hi⟩ := h.2 (τ j₁) (τ j₂) (fun e => hne (τ.injective e))
      exact ⟨ρ.symm i, by simpa using hi⟩
  · trivial

private def C2Extra (n mode r : ℕ) (A : Fin n → Fin n → ℕ) (prevRows : List (ℕ × ℕ × ℕ)) : Prop :=
  if mode = 2 ∧ r = 2 then
    ∃ (h3 : 3 < n),
      IsRowTriple A ⟨0, by omega⟩ (0, 1, 2) ∧
      IsRowTriple A ⟨1, by omega⟩ (0, 1, 3) ∧
      A ⟨2, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      A ⟨3, h3⟩ ⟨1, by omega⟩ = 1 ∧
      ¬(A ⟨2, by omega⟩ ⟨3, h3⟩ = 1 ∧ A ⟨2, by omega⟩ ⟨2, by omega⟩ = 0) ∧
      A ⟨3, h3⟩ ⟨2, by omega⟩ + A ⟨3, h3⟩ ⟨3, h3⟩ ≤ A ⟨2, by omega⟩ ⟨2, by omega⟩ + A ⟨2, by omega⟩ ⟨3, h3⟩
  else if mode = 2 ∧ r = 3 then
    ∃ (h3 : 3 < n) (t : ℕ × ℕ × ℕ) (rest : List (ℕ × ℕ × ℕ)),
      prevRows = t :: rest ∧
      IsRowTriple A ⟨0, by omega⟩ (0, 1, 2) ∧
      IsRowTriple A ⟨1, by omega⟩ (0, 1, 3) ∧
      IsRowTriple A ⟨2, by omega⟩ t ∧
      A ⟨2, by omega⟩ ⟨0, by omega⟩ = 1 ∧
      A ⟨3, h3⟩ ⟨1, by omega⟩ = 1 ∧
      A ⟨3, h3⟩ ⟨2, by omega⟩ + A ⟨3, h3⟩ ⟨3, h3⟩ ≤ A ⟨2, by omega⟩ ⟨2, by omega⟩ + A ⟨2, by omega⟩ ⟨3, h3⟩
  else True

private def PbCond (n r : ℕ) (A : Fin n → Fin n → ℕ) (st : State) : Prop :=
  match st.pb with
  | none => True
  | some (ph, slo, shi) =>
    ∃ (hr : r < n) (cstar : Fin n),
      (∀ j : Fin n, j.val < cstar.val → st.deg.getD j.val 0 ≠ 2) ∧
      st.deg.getD cstar.val 0 = 2 ∧
      A ⟨r, hr⟩ cstar = 1 ∧
      (∀ j₁ j₂ : Fin n, j₁ ≠ cstar → j₂ ≠ cstar → j₁ ≠ j₂ →
        A ⟨r, hr⟩ j₁ = 1 → A ⟨r, hr⟩ j₂ = 1 →
        let a := ph.getD j₁.val 0
        let b := ph.getD j₂.val 0
        slo < min a b ∨ (slo = min a b ∧ shi ≤ max a b)) ∧
      (∀ j₁ j₂ : Fin n, st.hist.getD j₁.val 0 = st.hist.getD j₂.val 0 →
        ph.getD j₁.val 0 = ph.getD j₂.val 0)

private def Matches (n mode r : ℕ) (A : Fin n → Fin n → ℕ) (st : State) : Prop :=
  st.hist.length = n ∧
  st.deg.length = n ∧
  (∀ j : Fin n, st.hist.getD j.val 0 = ∑ i : Fin n, if i.val < r then A i j * 2 ^ i.val else 0) ∧
  (∀ j : Fin n, st.deg.getD j.val 0 = ∑ i : Fin n, if i.val < r then A i j else 0) ∧
  (∀ t ∈ st.prevRows, ∃ i : Fin n, i.val < r ∧ IsRowTriple A i t) ∧
  st.p = ∏ i ∈ univ.filter (fun i : Fin n => i.val < r), ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val) ∧
  C2Extra n mode r A st.prevRows ∧
  PbCond n r A st

private lemma exists_other_two_cols {n : ℕ} (r : Fin n → ℕ) (hbit : ∀ j, r j ≤ 1)
    (hsum : ∑ j, r j = 3) (cstar : Fin n) (hc : r cstar = 1) :
    ∃ j₁ j₂ : Fin n, j₁.val < j₂.val ∧ j₁ ≠ cstar ∧ j₂ ≠ cstar ∧
      ∀ j : Fin n, r j = 1 ↔ j = cstar ∨ j = j₁ ∨ j = j₂ := by
  let S : Finset (Fin n) := univ.filter (fun j => r j = 1)
  have hScard : S.card = 3 := by
    have h1 : ∑ j : Fin n, r j = ∑ j ∈ S, 1 := by
      rw [← sum_filter_add_sum_filter_not univ (fun j => r j = 1)]
      have hz : ∑ j ∈ univ.filter (fun j => ¬r j = 1), r j = 0 :=
        sum_eq_zero fun j hj => by have := hbit j; have := (mem_filter.mp hj).2; omega
      rw [hz, add_zero]
      exact sum_congr rfl fun j hj => (mem_filter.mp hj).2
    simp only [sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hcS : cstar ∈ S := mem_filter.mpr ⟨mem_univ _, hc⟩
  have hEcard : (S.erase cstar).card = 2 := by rw [card_erase_of_mem hcS, hScard]
  obtain ⟨a, b, hab, hEq⟩ := Finset.card_eq_two.mp hEcard
  have haE : a ∈ S.erase cstar := by rw [hEq]; simp
  have hbE : b ∈ S.erase cstar := by rw [hEq]; simp
  have hac : a ≠ cstar := (mem_erase.mp haE).1
  have hbc : b ≠ cstar := (mem_erase.mp hbE).1
  have hspec : ∀ j : Fin n, r j = 1 ↔ j = cstar ∨ j = a ∨ j = b := by
    intro j
    have : r j = 1 ↔ j ∈ S := by simp [S]
    rw [this]
    by_cases hjc : j = cstar
    · subst hjc; simp [hcS]
    · have : j ∈ S ↔ j ∈ S.erase cstar := by simp [mem_erase, hjc]
      rw [this, hEq]; simp [hjc]
  by_cases hlt : a.val < b.val
  · exact ⟨a, b, hlt, hac, hbc, hspec⟩
  · have hlt' : b.val < a.val := by
      have : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    exact ⟨b, a, hlt', hbc, hac, fun j => by rw [hspec j]; tauto⟩

private lemma exists_row_ge_with_one {n r : ℕ} {A : Fin n → Fin n → ℕ}
    (hcol : ∑ i : Fin n, A i cstar = 3)
    (hlt : (∑ i : Fin n, if i.val < r then A i cstar else 0) < 3)
    (hbit : ∀ i, A i cstar ≤ 1) :
    ∃ i : Fin n, r ≤ i.val ∧ A i cstar = 1 := by
  by_contra hnone
  push Not at hnone
  have hge : ∑ i : Fin n, (if i.val < r then A i cstar else 0) = ∑ i : Fin n, A i cstar := by
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · rfl
    · have := hnone i (by omega)
      have := hbit i
      omega
  omega

private lemma exists_two_rows_ge_with_one {n r : ℕ} {A : Fin n → Fin n → ℕ}
    (hcol : ∑ i : Fin n, A i cstar = 3)
    (heq : (∑ i : Fin n, if i.val < r then A i cstar else 0) = 1)
    (hbit : ∀ i, A i cstar ≤ 1) :
    ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ r ≤ i₁.val ∧ r ≤ i₂.val ∧ A i₁ cstar = 1 ∧ A i₂ cstar = 1 := by
  let T : Finset (Fin n) := univ.filter (fun i => r ≤ i.val ∧ A i cstar = 1)
  have hTcard : T.card = 2 := by
    have hsplit : (∑ i : Fin n, A i cstar) =
        (∑ i : Fin n, if i.val < r then A i cstar else 0) +
        (∑ i : Fin n, if r ≤ i.val then A i cstar else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => by split_ifs <;> omega
    have hrem : (∑ i : Fin n, if r ≤ i.val then A i cstar else 0) = 2 := by omega
    have hsumT : (∑ i : Fin n, if r ≤ i.val then A i cstar else 0) = ∑ _i ∈ T, 1 := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin n => r ≤ i.val ∧ A i cstar = 1)]
      have hz : ∑ i ∈ univ.filter (fun i : Fin n => ¬(r ≤ i.val ∧ A i cstar = 1)),
          (if r ≤ i.val then A i cstar else 0) = 0 :=
        sum_eq_zero fun i hi => by
          have := (mem_filter.mp hi).2; have := hbit i
          split_ifs <;> omega
      rw [hz, add_zero]
      exact sum_congr rfl fun i hi => by
        obtain ⟨h1, h2⟩ := (mem_filter.mp hi).2
        simp [h1, h2]
    simp only [sum_const, smul_eq_mul, mul_one] at hsumT
    omega
  obtain ⟨i₁, i₂, hne, hEq⟩ := Finset.card_eq_two.mp hTcard
  have h1 : i₁ ∈ T := by rw [hEq]; simp
  have h2 : i₂ ∈ T := by rw [hEq]; simp
  exact ⟨i₁, i₂, hne, (mem_filter.mp h1).2.1, (mem_filter.mp h2).2.1,
         (mem_filter.mp h1).2.2, (mem_filter.mp h2).2.2⟩

set_option maxHeartbeats 8000000 in
private lemma dfs_sound (n mode : ℕ) (hn3 : 3 ≤ n) (hn10 : n ≤ 10)
    (hmode : mode = 1 ∨ mode = 2 ∨ mode = 3) :
    ∀ (rem : ℕ) (hrem : rem ≤ n - 2) (st : State),
      dfs n mode rem st = true →
      ∀ (A : Fin n → Fin n → ℕ),
        IsCubic A → NoCut A → ModeCond n mode A → Matches n mode (n - rem) A st →
        (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ∈ values n
  | 0, _, st, htrue, A, hA, _, _, hM => by
    simp only [Nat.sub_zero] at hM
    simp only [dfs] at htrue
    have hflt : univ.filter (fun i : Fin n => i.val < n) = univ := by
      ext i; simp [i.isLt]
    have hp : st.p = ∏ i : Fin n, ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val) := by
      rw [hM.2.2.2.2.2.1, hflt]
    have hperm := read_permanent_n n (by omega) hn10 A hA.2.1
    rw [← hp] at hperm
    rw [← hperm]
    exact mem_values_of_testBit n hn3 hn10 _ htrue
  | rem + 1, hrem, st, htrue, A, hA, hnc, hmc, hM => by
    set r := n - (rem + 1) with hr_def
    have hr_lt : r < n := by omega
    have hr_ge : 2 ≤ r := by omega
    have hstep_all : (stepChildren n mode r (rem + 1) st).all (dfs n mode rem) = true := htrue
    obtain ⟨hlenH, hlenD, hHist, hDeg, hPrev, hP, hC2, hPb⟩ := hM
    -- Feasibility holds for every column of A
    have hfeas : st.deg.all (fun d => decide (3 - d ≤ rem + 1)) = true := by
      rw [List.all_eq_true]
      intro d hd
      rw [List.mem_iff_getElem] at hd
      obtain ⟨j, hj, rfl⟩ := hd
      have hjn : j < n := by omega
      have hdj : st.deg[j] = st.deg.getD j 0 := getElem_eq_getD st.deg j hj
      rw [hdj, hDeg ⟨j, hjn⟩]
      have hcol := hA.2.2 ⟨j, hjn⟩
      have hsplit : ∑ i : Fin n, A i ⟨j, hjn⟩ =
          (∑ i : Fin n, if i.val < r then A i ⟨j, hjn⟩ else 0) +
          (∑ i : Fin n, if r ≤ i.val then A i ⟨j, hjn⟩ else 0) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => by split_ifs <;> omega
      have hrem_le : (∑ i : Fin n, if r ≤ i.val then A i ⟨j, hjn⟩ else 0) ≤ rem + 1 := by
        calc (∑ i : Fin n, if r ≤ i.val then A i ⟨j, hjn⟩ else 0)
            ≤ ∑ i ∈ univ.filter (fun i : Fin n => r ≤ i.val), 1 := by
              rw [← sum_filter]; exact sum_le_sum fun i _ => hA.1 i ⟨j, hjn⟩
          _ = (univ.filter (fun i : Fin n => r ≤ i.val)).card := by simp
          _ = rem + 1 := by
              have hc : (univ.filter (fun i : Fin n => i.val < r)).card +
                  (univ.filter (fun i : Fin n => r ≤ i.val)).card = n := by
                have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i.val < r)
                simp only [card_univ, Fintype.card_fin, not_lt] at this
                exact this
              have hltc : (univ.filter (fun i : Fin n => i.val < r)).card = r := by
                have : univ.filter (fun i : Fin n => i.val < r) =
                    (Finset.range r).attach.image (fun x => ⟨x.1, lt_trans (mem_range.mp x.2) hr_lt⟩) := by
                  ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
                  constructor
                  · intro hi; exact ⟨⟨i.val, mem_range.mpr hi⟩, Fin.ext rfl⟩
                  · rintro ⟨⟨k, hk⟩, hki⟩; rw [← hki]; exact mem_range.mp hk
                rw [this, card_image_of_injective]
                · simp
                · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
              omega
      exact decide_eq_true (by omega)
    -- Step 1: pick cstar (either first deg=2 col, or first deg=1 col; both-none contradicts NoCut!)
    have hpick_exists :
        ∃ (cstar : Fin n) (isDeg1 : Bool),
          (if isDeg1 then
             findFirstEq st.deg 2 0 = none ∧ findFirstEq st.deg 1 0 = some cstar.val
           else
             findFirstEq st.deg 2 0 = some cstar.val) ∧
          (∀ j : Fin n, st.hist.getD j.val 0 = st.hist.getD cstar.val 0 → cstar.val ≤ j.val) := by
      cases h2 : findFirstEq st.deg 2 0 with
      | some c =>
        obtain ⟨hcl, hcd, hcmin⟩ := findFirstEq_some st.deg 2 c h2
        have hcn : c < n := by omega
        refine ⟨⟨c, hcn⟩, false, h2, fun j hj => ?_⟩
        by_contra hlt; dsimp at hlt
        have hdj : st.deg.getD j.val 0 = 2 := by
          have hent := hist_eq_imp_entries_eq (le_of_lt hr_lt) hA.1 (j₁ := j) (j₂ := ⟨c, hcn⟩)
            (by rw [← hHist j, ← hHist ⟨c, hcn⟩, hj])
          rw [hDeg j]
          rw [hDeg ⟨c, hcn⟩] at hcd
          have heq : (∑ i : Fin n, if i.val < r then A i j else 0) =
              ∑ i : Fin n, if i.val < r then A i ⟨c, hcn⟩ else 0 :=
            sum_congr rfl fun i _ => by split_ifs with hi; exact hent i hi; rfl
          rw [heq]; exact hcd
        exact hcmin j.val (by omega) hdj
      | none =>
        cases h1 : findFirstEq st.deg 1 0 with
        | some c =>
          obtain ⟨hcl, hcd, hcmin⟩ := findFirstEq_some st.deg 1 c h1
          have hcn : c < n := by omega
          refine ⟨⟨c, hcn⟩, true, ⟨h2, h1⟩, fun j hj => ?_⟩
          by_contra hlt; dsimp at hlt
          have hdj : st.deg.getD j.val 0 = 1 := by
            have hent := hist_eq_imp_entries_eq (le_of_lt hr_lt) hA.1 (j₁ := j) (j₂ := ⟨c, hcn⟩)
              (by rw [← hHist j, ← hHist ⟨c, hcn⟩, hj])
            rw [hDeg j]
            rw [hDeg ⟨c, hcn⟩] at hcd
            have heq : (∑ i : Fin n, if i.val < r then A i j else 0) =
                ∑ i : Fin n, if i.val < r then A i ⟨c, hcn⟩ else 0 :=
              sum_congr rfl fun i _ => by split_ifs with hi; exact hent i hi; rfl
            rw [heq]; exact hcd
          exact hcmin j.val (by omega) hdj
        | none =>
          -- Disconnected! Contradicts NoCut A!
          exfalso
          have hno2 := findFirstEq_none_aux st.deg 2 0 h2
          have hno1 := findFirstEq_none_aux st.deg 1 0 h1
          let s : Finset (Fin n) := univ.filter (fun i => i.val < r)
          let t : Finset (Fin n) := univ.filter (fun j => st.deg.getD j.val 0 = 3)
          have hdeg03 : ∀ j : Fin n, st.deg.getD j.val 0 = 0 ∨ st.deg.getD j.val 0 = 3 := by
            intro j
            have hn2 := hno2 j.val (by omega)
            have hn1 := hno1 j.val (by omega)
            have hle3 : st.deg.getD j.val 0 ≤ 3 := by
              rw [hDeg j]
              calc (∑ i : Fin n, if i.val < r then A i j else 0)
                  ≤ ∑ i : Fin n, A i j := sum_le_sum fun i _ => by split_ifs <;> omega
                _ = 3 := hA.2.2 j
            omega
          have hscard : s.card = r := by
            have : s = (Finset.range r).attach.image (fun x => ⟨x.1, lt_trans (mem_range.mp x.2) hr_lt⟩) := by
              ext i; simp only [s, mem_filter, mem_univ, true_and, mem_image, mem_attach]
              constructor
              · intro hi; exact ⟨⟨i.val, mem_range.mpr hi⟩, Fin.ext rfl⟩
              · rintro ⟨⟨k, hk⟩, hki⟩; rw [← hki]; exact mem_range.mp hk
            rw [this, card_image_of_injective]
            · simp
            · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
          have hsum_deg : ∑ j : Fin n, st.deg.getD j.val 0 = 3 * r := by
            simp_rw [hDeg]
            rw [sum_comm]
            have : (∑ i : Fin n, ∑ j : Fin n, if i.val < r then A i j else 0) = ∑ i ∈ s, ∑ j : Fin n, A i j := by
              rw [← sum_filter]
              refine sum_congr rfl fun i _ => ?_
              split_ifs with hi
              · rfl
              · simp
            rw [this]
            simp only [hA.2.1, sum_const, smul_eq_mul, hscard, mul_comm]
          have hsum_t : ∑ j : Fin n, st.deg.getD j.val 0 = 3 * t.card := by
            rw [← sum_filter_add_sum_filter_not univ (fun j : Fin n => st.deg.getD j.val 0 = 3)]
            have h1t : ∑ j ∈ t, st.deg.getD j.val 0 = 3 * t.card := by
              rw [sum_congr rfl (fun j hj => (mem_filter.mp hj).2)]
              simp [mul_comm]
            have h0t : ∑ j ∈ univ.filter (fun j : Fin n => ¬st.deg.getD j.val 0 = 3), st.deg.getD j.val 0 = 0 :=
              sum_eq_zero fun j hj => by rcases hdeg03 j with h | h; exact h; exact absurd h (mem_filter.mp hj).2
            change (∑ j ∈ t, st.deg.getD j.val 0) + _ = _
            rw [h1t, h0t, add_zero]
          obtain ⟨i, hi, j, hj, hAij⟩ := hnc s t (by omega) (by omega) (by omega)
          have hdj0 : st.deg.getD j.val 0 = 0 := by
            rcases hdeg03 j with h | h
            · exact h
            · exact absurd (mem_filter.mpr ⟨mem_univ _, h⟩) hj
          rw [hDeg j] at hdj0
          have hle : A i j ≤ ∑ i' : Fin n, if i'.val < r then A i' j else 0 := by
            have := single_le_sum (s := univ) (f := fun i' : Fin n => if i'.val < r then A i' j else 0)
              (fun _ _ => Nat.zero_le _) (mem_univ i)
            simpa [(mem_filter.mp hi).2] using this
          omega
    obtain ⟨cstar, isDeg1, hpick, hcmin⟩ := hpick_exists
    -- Step 2: Row permutation ρ fixing all rows < r so that row r contains cstar (and pair_bound if isDeg1!)
    have hrow_perm :
        ∃ ρ : Equiv.Perm (Fin n),
          (∀ i : Fin n, i.val < r → ρ i = i) ∧
          A (ρ ⟨r, hr_lt⟩) cstar = 1 ∧
          C2Extra n mode r (fun i j => A (ρ i) j) st.prevRows ∧
          PbCond n r (fun i j => A (ρ i) j) st ∧
          (isDeg1 = true →
            ∃ hr1 : r + 1 < n, A (ρ ⟨r + 1, hr1⟩) cstar = 1 ∧
              ∀ a₁ b₁ a₂ b₂ : Fin n,
                a₁ ≠ cstar → b₁ ≠ cstar → a₁ ≠ b₁ → A (ρ ⟨r, hr_lt⟩) a₁ = 1 → A (ρ ⟨r, hr_lt⟩) b₁ = 1 →
                a₂ ≠ cstar → b₂ ≠ cstar → a₂ ≠ b₂ → A (ρ ⟨r + 1, hr1⟩) a₂ = 1 → A (ρ ⟨r + 1, hr1⟩) b₂ = 1 →
                let lo1 := min (st.hist.getD a₁.val 0) (st.hist.getD b₁.val 0)
                let hi1 := max (st.hist.getD a₁.val 0) (st.hist.getD b₁.val 0)
                let lo2 := min (st.hist.getD a₂.val 0) (st.hist.getD b₂.val 0)
                let hi2 := max (st.hist.getD a₂.val 0) (st.hist.getD b₂.val 0)
                lo1 < lo2 ∨ (lo1 = lo2 ∧ hi1 ≤ hi2)) := by
      cases hdeg1_eq : isDeg1 with
      | false =>
        simp only [hdeg1_eq, Bool.false_eq_true, ↓reduceIte] at hpick
        obtain ⟨_, hcd, hcmin2⟩ := findFirstEq_some st.deg 2 cstar.val hpick
        -- Check if st.pb is some, or if C2 at r=2/3 (in all these cases row r already has A r cstar = 1!)
        by_cases halready : A ⟨r, hr_lt⟩ cstar = 1
        · exact ⟨Equiv.refl _, fun _ _ => rfl, halready, hC2, hPb, fun h => by cases h⟩
        · -- Then neither pb = some nor (mode=2 ∧ (r=2 ∨ r=3)) can hold!
          have hpb_none : st.pb = none := by
            cases hpb : st.pb with
            | none => rfl
            | some x =>
              unfold PbCond at hPb
              rw [hpb] at hPb
              obtain ⟨_, c', hc'min, hc'deg, hc'A, _, _⟩ := hPb
              have hc_eq : c' = cstar := by
                apply Fin.ext
                by_contra hne
                by_cases hlt : c'.val < cstar.val
                · exact hcmin2 c'.val hlt hc'deg
                · exact hc'min cstar (by omega) hcd
              subst hc_eq
              exact absurd hc'A halready
          have hnotC2 : ¬(mode = 2 ∧ r = 2) ∧ ¬(mode = 2 ∧ r = 3) := by
            constructor
            · rintro ⟨hm2, hr2⟩
              unfold C2Extra at hC2
              simp only [hm2, hr2, and_self, ↓reduceIte] at hC2
              obtain ⟨h3n, hR0, hR1, hA20, _, _, _⟩ := hC2
              have hd0 : st.deg.getD 0 0 = 2 := by
                rw [hDeg ⟨0, by omega⟩]
                have hsplit : (∑ i : Fin n, if i.val < r then A i ⟨0, by omega⟩ else 0) =
                    A ⟨0, by omega⟩ ⟨0, by omega⟩ + A ⟨1, by omega⟩ ⟨0, by omega⟩ := by
                  have hflt : univ.filter (fun i : Fin n => i.val < r) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
                    ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
                  rw [← sum_filter, hflt, sum_pair (by intro h; have := congrArg Fin.val h; (try dsimp at this); omega)]
                rw [hsplit, (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                    (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl)]
              have hc0 : cstar = ⟨0, by omega⟩ := by
                apply Fin.ext
                by_contra hne; dsimp at hne
                exact hcmin2 0 (by omega) hd0
              subst hc0
              have : (⟨r, hr_lt⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext hr2
              rw [this] at halready
              exact halready hA20
            · rintro ⟨hm2, hr3⟩
              unfold C2Extra at hC2
              have hne23 : ¬(mode = 2 ∧ r = 2) := by omega
              simp only [hne23, ↓reduceIte, hm2, hr3, and_self] at hC2
              obtain ⟨h3n, _, _, _, hR0, hR1, _, hA20, hA31, _⟩ := hC2
              have hA21 : A ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
                by_contra hnz
                have h1 : A ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by have := hA.1 ⟨2, by omega⟩ ⟨1, by omega⟩; omega
                have hcol0 : ∀ i : Fin n, 3 ≤ i.val → A i ⟨0, by omega⟩ = 0 := by
                  have hc0 := hA.2.2 ⟨0, by omega⟩
                  have hsum3 : A ⟨0, by omega⟩ ⟨0, by omega⟩ + A ⟨1, by omega⟩ ⟨0, by omega⟩ + A ⟨2, by omega⟩ ⟨0, by omega⟩ = 3 := by
                    rw [(hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                        (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), hA20]
                  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆ univ := subset_univ _
                  have hs := Finset.sum_sdiff hsub (f := fun i => A i ⟨0, by omega⟩)
                  have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨0, by omega⟩ = 3 := by
                    rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff])]; omega
                  rw [hpair, hc0] at hs
                  have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨0, by omega⟩ = 0 := by omega
                  intro i hi
                  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
                have hcol1 : ∀ i : Fin n, 3 ≤ i.val → A i ⟨1, by omega⟩ = 0 := by
                  have hc1 := hA.2.2 ⟨1, by omega⟩
                  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)) ⊆ univ := subset_univ _
                  have hs := Finset.sum_sdiff hsub (f := fun i => A i ⟨1, by omega⟩)
                  have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨1, by omega⟩ = 3 := by
                    rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                        (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)),
                        (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), h1]
                  rw [hpair, hc1] at hs
                  have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨1, by omega⟩ = 0 := by omega
                  intro i hi
                  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
                unfold ModeCond at hmc
                simp only [hm2, ↓reduceIte] at hmc
                obtain ⟨i, hi⟩ := hmc.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro e; have := congrArg Fin.val e; (try dsimp at this); omega)
                by_cases hi3 : i.val < 3
                · have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
                    simp only [Fin.ext_iff]; omega
                  rcases this with rfl | rfl | rfl
                  · exact hi (by rw [(hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                                     (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                  · exact hi (by rw [(hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                                     (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                  · exact hi (by rw [hA20, h1])
                · exact hi (by rw [hcol0 i (by omega), hcol1 i (by omega)])
              have hflt3 : univ.filter (fun i : Fin n => i.val < r) =
                  {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
                ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
              have hd0 : st.deg.getD 0 0 = 3 := by
                rw [hDeg ⟨0, by omega⟩, ← sum_filter, hflt3, sum_insert (by simp [Fin.ext_iff]),
                    sum_pair (by simp [Fin.ext_iff]),
                    (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                    (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), hA20]
              have hd1 : st.deg.getD 1 0 = 2 := by
                rw [hDeg ⟨1, by omega⟩, ← sum_filter, hflt3, sum_insert (by simp [Fin.ext_iff]),
                    sum_pair (by simp [Fin.ext_iff]),
                    (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)),
                    (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), hA21]
              have hc1 : cstar = ⟨1, by omega⟩ := by
                apply Fin.ext
                by_contra hne; dsimp at hne
                by_cases h0 : cstar.val = 0
                · rw [h0, hd0] at hcd; omega
                · exact hcmin2 1 (by omega) hd1
              subst hc1
              have : (⟨r, hr_lt⟩ : Fin n) = ⟨3, h3n⟩ := Fin.ext hr3
              rw [this] at halready
              exact halready hA31
          -- Swap some row i ≥ r with A i cstar = 1 into position r
          obtain ⟨i, hir, hAi⟩ := exists_row_ge_with_one (hA.2.2 cstar)
            (by rw [← hDeg cstar]; omega)
            (fun u => hA.1 u cstar)
          refine ⟨Equiv.swap ⟨r, hr_lt⟩ i, ?_, by simpa using hAi, ?_, ?_, fun h => by cases h⟩
          · intro u hu
            exact Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
              (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
          · unfold C2Extra; simp only [hnotC2.1, hnotC2.2, ↓reduceIte]; trivial
          · unfold PbCond; rw [hpb_none]
      | true =>
        simp only [hdeg1_eq, ↓reduceIte] at hpick
        obtain ⟨hno2, h1⟩ := hpick
        have hno2' := findFirstEq_none_aux st.deg 2 0 hno2
        obtain ⟨_, hcd1, _⟩ := findFirstEq_some st.deg 1 cstar.val h1
        have hpb_none : st.pb = none := by
          cases hpb : st.pb with
          | none => rfl
          | some x =>
            unfold PbCond at hPb
            rw [hpb] at hPb
            obtain ⟨_, c', _, hc'deg, _, _, _⟩ := hPb
            exact absurd hc'deg (hno2' c'.val (by omega))
        have hnotC2 : ¬(mode = 2 ∧ r = 2) ∧ ¬(mode = 2 ∧ r = 3) := by
          constructor
          · rintro ⟨hm2, hr2⟩
            unfold C2Extra at hC2
            simp only [hm2, hr2, and_self, ↓reduceIte] at hC2
            obtain ⟨h3n, hR0, hR1, _, _, _, _⟩ := hC2
            have hd0 : st.deg.getD 0 0 = 2 := by
              rw [hDeg ⟨0, by omega⟩, ← sum_filter]
              have hflt : univ.filter (fun i : Fin n => i.val < r) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
                ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
              rw [hflt, sum_pair (by intro h; have := congrArg Fin.val h; (try dsimp at this); omega),
                  (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                  (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl)]
            exact hno2' 0 (by omega) hd0
          · rintro ⟨hm2, hr3⟩
            unfold C2Extra at hC2
            have hne23 : ¬(mode = 2 ∧ r = 2) := by omega
            simp only [hne23, ↓reduceIte, hm2, hr3, and_self] at hC2
            obtain ⟨h3n, _, _, _, hR0, hR1, _, hA20, _, _⟩ := hC2
            have hA21 : A ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
              by_contra hnz
              have h1v : A ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by have := hA.1 ⟨2, by omega⟩ ⟨1, by omega⟩; omega
              have hcol0 : ∀ i : Fin n, 3 ≤ i.val → A i ⟨0, by omega⟩ = 0 := by
                have hc0 := hA.2.2 ⟨0, by omega⟩
                have hs := Finset.sum_sdiff (subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)))
                  (f := fun i => A i ⟨0, by omega⟩)
                have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨0, by omega⟩ = 3 := by
                  rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                      (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                      (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), hA20]
                rw [hpair, hc0] at hs
                have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨0, by omega⟩ = 0 := by omega
                intro i hi
                exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
              have hcol1 : ∀ i : Fin n, 3 ≤ i.val → A i ⟨1, by omega⟩ = 0 := by
                have hc1 := hA.2.2 ⟨1, by omega⟩
                have hs := Finset.sum_sdiff (subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)))
                  (f := fun i => A i ⟨1, by omega⟩)
                have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨1, by omega⟩ = 3 := by
                  rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                      (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)),
                      (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), h1v]
                rw [hpair, hc1] at hs
                have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A i ⟨1, by omega⟩ = 0 := by omega
                intro i hi
                exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
              unfold ModeCond at hmc; simp only [hm2, ↓reduceIte] at hmc
              obtain ⟨i, hi⟩ := hmc.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro e; have := congrArg Fin.val e; (try dsimp at this); omega)
              by_cases hi3 : i.val < 3
              · have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by simp only [Fin.ext_iff]; omega
                rcases this with rfl | rfl | rfl
                · exact hi (by rw [(hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                · exact hi (by rw [(hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                · exact hi (by rw [hA20, h1v])
              · exact hi (by rw [hcol0 i (by omega), hcol1 i (by omega)])
            have hd1 : st.deg.getD 1 0 = 2 := by
              rw [hDeg ⟨1, by omega⟩, ← sum_filter]
              have hflt3 : univ.filter (fun i : Fin n => i.val < r) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
                ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
              rw [hflt3, sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                  (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)),
                  (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), hA21]
            exact hno2' 1 (by omega) hd1
        obtain ⟨u₁, u₂, hu_ne, hu1r, hu2r, hAu1, hAu2⟩ :=
          exists_two_rows_ge_with_one (hA.2.2 cstar) (by rw [← hDeg cstar]; simpa using hcd1) (fun u => hA.1 u cstar)
        have hr1_lt : r + 1 < n := by
          have : u₁.val ≠ u₂.val := fun e => hu_ne (Fin.ext e)
          omega
        obtain ⟨p₁, q₁, _, hp1c, hq1c, hsp1⟩ := exists_other_two_cols (A u₁) (hA.1 u₁) (hA.2.1 u₁) cstar hAu1
        obtain ⟨p₂, q₂, _, hp2c, hq2c, hsp2⟩ := exists_other_two_cols (A u₂) (hA.1 u₂) (hA.2.1 u₂) cstar hAu2
        let lo1 := min (st.hist.getD p₁.val 0) (st.hist.getD q₁.val 0)
        let hi1 := max (st.hist.getD p₁.val 0) (st.hist.getD q₁.val 0)
        let lo2 := min (st.hist.getD p₂.val 0) (st.hist.getD q₂.val 0)
        let hi2 := max (st.hist.getD p₂.val 0) (st.hist.getD q₂.val 0)
        -- Pick ordered pair (w₁, w₂) ∈ {(u₁, u₂), (u₂, u₁)}
        have hordered : ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ r ≤ w₁.val ∧ r ≤ w₂.val ∧
            A w₁ cstar = 1 ∧ A w₂ cstar = 1 ∧
            ∀ a₁ b₁ a₂ b₂ : Fin n,
              a₁ ≠ cstar → b₁ ≠ cstar → a₁ ≠ b₁ → A w₁ a₁ = 1 → A w₁ b₁ = 1 →
              a₂ ≠ cstar → b₂ ≠ cstar → a₂ ≠ b₂ → A w₂ a₂ = 1 → A w₂ b₂ = 1 →
              let x1 := min (st.hist.getD a₁.val 0) (st.hist.getD b₁.val 0)
              let y1 := max (st.hist.getD a₁.val 0) (st.hist.getD b₁.val 0)
              let x2 := min (st.hist.getD a₂.val 0) (st.hist.getD b₂.val 0)
              let y2 := max (st.hist.getD a₂.val 0) (st.hist.getD b₂.val 0)
              x1 < x2 ∨ (x1 = x2 ∧ y1 ≤ y2) := by
          have pair_eq {u : Fin n} {p q a b : Fin n}
              (hsp : ∀ j, A u j = 1 ↔ j = cstar ∨ j = p ∨ j = q)
              (hac : a ≠ cstar) (hbc : b ≠ cstar) (hab : a ≠ b) (ha : A u a = 1) (hb : A u b = 1) :
              (a = p ∧ b = q) ∨ (a = q ∧ b = p) := by
            have ha' := (hsp a).mp ha
            have hb' := (hsp b).mp hb
            rcases ha' with rfl | rfl | rfl
            · exact absurd rfl hac
            · rcases hb' with rfl | rfl | rfl
              · exact absurd rfl hbc
              · exact absurd rfl hab
              · exact Or.inl ⟨rfl, rfl⟩
            · rcases hb' with rfl | rfl | rfl
              · exact absurd rfl hbc
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl hab
          by_cases hle : lo1 < lo2 ∨ (lo1 = lo2 ∧ hi1 ≤ hi2)
          · refine ⟨u₁, u₂, hu_ne, hu1r, hu2r, hAu1, hAu2, fun a₁ b₁ a₂ b₂ ha1c hb1c hab1 ha1 hb1 ha2c hb2c hab2 ha2 hb2 => ?_⟩
            rcases pair_eq hsp1 ha1c hb1c hab1 ha1 hb1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases pair_eq hsp2 ha2c hb2c hab2 ha2 hb2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simpa only [min_comm, max_comm] using hle
          · have hle' : lo2 < lo1 ∨ (lo2 = lo1 ∧ hi2 ≤ hi1) := by omega
            refine ⟨u₂, u₁, hu_ne.symm, hu2r, hu1r, hAu2, hAu1, fun a₁ b₁ a₂ b₂ ha1c hb1c hab1 ha1 hb1 ha2c hb2c hab2 ha2 hb2 => ?_⟩
            rcases pair_eq hsp2 ha1c hb1c hab1 ha1 hb1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases pair_eq hsp1 ha2c hb2c hab2 ha2 hb2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simpa only [min_comm, max_comm] using hle'
        obtain ⟨w₁, w₂, hw_ne, hw1r, hw2r, hAw1, hAw2, hword⟩ := hordered
        -- Build ρ fixing < r with ρ r = w₁ and ρ (r + 1) = w₂
        let ρ₁ := Equiv.swap ⟨r, hr_lt⟩ w₁
        have hρ1_fix : ∀ u : Fin n, u.val < r → ρ₁ u = u := fun u hu =>
          Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
            (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
        let w₂' := ρ₁.symm w₂
        have hw2'_ge : r + 1 ≤ w₂'.val := by
          have hne_r : w₂' ≠ ⟨r, hr_lt⟩ := by
            intro e
            have : w₂ = ρ₁ ⟨r, hr_lt⟩ := by rw [← e, Equiv.apply_symm_apply]
            simp only [ρ₁, Equiv.swap_apply_left] at this
            exact hw_ne.symm this
          have hge_r : r ≤ w₂'.val := by
            by_contra hlt
            have := hρ1_fix w₂' (by omega)
            rw [Equiv.apply_symm_apply] at this
            omega
          have : w₂'.val ≠ r := fun e => hne_r (Fin.ext e)
          omega
        let ρ := (Equiv.swap ⟨r + 1, hr1_lt⟩ w₂').trans ρ₁
        have hρ_fix : ∀ u : Fin n, u.val < r → ρ u = u := fun u hu => by
          simp only [ρ, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
                (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)]
          exact hρ1_fix u hu
        have hρ_r : ρ ⟨r, hr_lt⟩ = w₁ := by
          simp only [ρ, Equiv.trans_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
                (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)]
          simp [ρ₁]
        have hρ_r1 : ρ ⟨r + 1, hr1_lt⟩ = w₂ := by
          simp only [ρ, Equiv.trans_apply, Equiv.swap_apply_left, w₂', Equiv.apply_symm_apply]
        refine ⟨ρ, hρ_fix, by rw [hρ_r]; exact hAw1, ?_, ?_, ?_⟩
        · unfold C2Extra; simp only [hnotC2.1, hnotC2.2, ↓reduceIte]; trivial
        · unfold PbCond; rw [hpb_none]
        · intro _
          refine ⟨hr1_lt, by rw [hρ_r1]; exact hAw2, ?_⟩
          rw [hρ_r, hρ_r1]
          exact hword
    obtain ⟨ρ, hρ_fix, hAρ_rc, hC2_ρ, hPb_ρ, hDeg1_ρ⟩ := hrow_perm
    let A1 : Fin n → Fin n → ℕ := fun i j => A (ρ i) j
    change C2Extra n mode r A1 st.prevRows at hC2_ρ
    change PbCond n r A1 st at hPb_ρ
    have hA1_cubic : IsCubic A1 := isCubic_relabel hA ρ (Equiv.refl _)
    have hA1_nc : NoCut A1 := noCut_relabel hnc ρ (Equiv.refl _)
    have hA1_mc : ModeCond n mode A1 := modeCond_relabel hmc ρ (Equiv.refl _)
    have hA1_lt : ∀ i : Fin n, i.val < r → ∀ j, A1 i j = A i j := fun i hi j => by
      dsimp [A1]; rw [hρ_fix i hi]
    -- Step 3: Column permutation τ preserving st.hist and fixing cstar, left-aligning row r of A1!
    let S_r : Finset (Fin n) := univ.filter (fun j => A1 ⟨r, hr_lt⟩ j = 1)
    have hcS_r : cstar ∈ S_r := mem_filter.mpr ⟨mem_univ _, hAρ_rc⟩
    obtain ⟨τ, hτ_hist, hτ_c, hτ_left⟩ :=
      left_align (fun j : Fin n => st.hist.getD j.val 0) cstar hcmin S_r hcS_r
    let A2 : Fin n → Fin n → ℕ := fun i j => A1 i (τ j)
    have hA2_cubic : IsCubic A2 := isCubic_relabel hA1_cubic (Equiv.refl _) τ
    have hA2_nc : NoCut A2 := noCut_relabel hA1_nc (Equiv.refl _) τ
    have hA2_mc : ModeCond n mode A2 := modeCond_relabel hA1_mc (Equiv.refl _) τ
    have hperm_eq : (∑ σ : Equiv.Perm (Fin n), ∏ i, A2 i (σ i)) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
      have h1 := relabel A1 (Equiv.refl _) τ
      have h2 := relabel A ρ (Equiv.refl _)
      exact h1.trans h2
    have hA2_lt : ∀ i : Fin n, i.val < r → ∀ j, A2 i j = A i j := by
      intro i hi j
      dsimp only [A2]
      rw [hA1_lt i hi (τ j)]
      exact hist_eq_imp_entries_eq (le_of_lt hr_lt) hA.1
        (by rw [← hHist (τ j), ← hHist j, hτ_hist j]) i hi
    have hA2_rc : A2 ⟨r, hr_lt⟩ cstar = 1 := by dsimp [A2]; rw [hτ_c]; exact hAρ_rc
    -- Obtain j1 < j2 (other two 1-columns in row r of A2)
    obtain ⟨j₁, j₂, hj12, hj1c, hj2c, hrow_spec⟩ :=
      exists_other_two_cols (A2 ⟨r, hr_lt⟩) (hA2_cubic.1 _) (hA2_cubic.2.1 _) cstar hA2_rc
    have hj1_ne_c : j₁.val ≠ cstar.val := fun e => hj1c (Fin.ext e)
    have hj2_ne_c : j₂.val ≠ cstar.val := fun e => hj2c (Fin.ext e)
    have hj1_deg : st.deg.getD j₁.val 0 < 3 := by
      rw [hDeg j₁]
      have hsum := hA2_cubic.2.2 j₁
      have heq_lt : (∑ i : Fin n, if i.val < r then A i j₁ else 0) =
          ∑ i : Fin n, if i.val < r then A2 i j₁ else 0 :=
        sum_congr rfl fun i _ => by split_ifs with hi; exact (hA2_lt i hi j₁).symm; rfl
      rw [heq_lt]
      have hge1 : (∑ i : Fin n, if i.val < r then A2 i j₁ else 0) + A2 ⟨r, hr_lt⟩ j₁ ≤ ∑ i : Fin n, A2 i j₁ := by
        have hlt_eq : (∑ i : Fin n, if i.val < r then A2 i j₁ else 0) =
            ∑ i ∈ univ.filter (fun i : Fin n => i.val < r), A2 i j₁ := (sum_filter _ _).symm
        rw [hlt_eq]
        have hnot : (⟨r, hr_lt⟩ : Fin n) ∉ univ.filter (fun i : Fin n => i.val < r) := by simp
        rw [← sum_insert hnot]
        exact sum_le_sum_of_subset (subset_univ _)
      have h1 : A2 ⟨r, hr_lt⟩ j₁ = 1 := (hrow_spec j₁).mpr (Or.inr (Or.inl rfl))
      omega
    have hj2_deg : st.deg.getD j₂.val 0 < 3 := by
      rw [hDeg j₂]
      have hsum := hA2_cubic.2.2 j₂
      have heq_lt : (∑ i : Fin n, if i.val < r then A i j₂ else 0) =
          ∑ i : Fin n, if i.val < r then A2 i j₂ else 0 :=
        sum_congr rfl fun i _ => by split_ifs with hi; exact (hA2_lt i hi j₂).symm; rfl
      rw [heq_lt]
      have hge1 : (∑ i : Fin n, if i.val < r then A2 i j₂ else 0) + A2 ⟨r, hr_lt⟩ j₂ ≤ ∑ i : Fin n, A2 i j₂ := by
        have hlt_eq : (∑ i : Fin n, if i.val < r then A2 i j₂ else 0) =
            ∑ i ∈ univ.filter (fun i : Fin n => i.val < r), A2 i j₂ := (sum_filter _ _).symm
        rw [hlt_eq]
        have hnot : (⟨r, hr_lt⟩ : Fin n) ∉ univ.filter (fun i : Fin n => i.val < r) := by simp
        rw [← sum_insert hnot]
        exact sum_le_sum_of_subset (subset_univ _)
      have h1 : A2 ⟨r, hr_lt⟩ j₂ = 1 := (hrow_spec j₂).mpr (Or.inr (Or.inr rfl))
      omega
    -- Left-alignment checks for j1 and j2
    have hj1_first : (List.range j₁.val).all
        (fun k => k == cstar.val || st.hist.getD k 0 != st.hist.getD j₁.val 0) = true := by
      rw [List.all_eq_true]
      intro k hk
      have hkj1 : k < j₁.val := List.mem_range.mp hk
      have hkn : k < n := lt_trans hkj1 j₁.isLt
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      by_cases hkc : k = cstar.val
      · exact Or.inl hkc
      · right
        intro heq
        have hmem := hτ_left ⟨k, hkn⟩ j₁ hkj1 heq (mem_filter.mpr ⟨mem_univ _, (hrow_spec j₁).mpr (Or.inr (Or.inl rfl))⟩)
        have hA2k : A2 ⟨r, hr_lt⟩ ⟨k, hkn⟩ = 1 := (mem_filter.mp hmem).2
        rcases (hrow_spec ⟨k, hkn⟩).mp hA2k with h | h | h
        · exact hkc (congrArg Fin.val h)
        · have := congrArg Fin.val h; (try dsimp at this); omega
        · have := congrArg Fin.val h; (try dsimp at this); omega
    have hj2_first : (List.range j₂.val).all
        (fun k => k == cstar.val || k == j₁.val || st.hist.getD k 0 != st.hist.getD j₂.val 0) = true := by
      rw [List.all_eq_true]
      intro k hk
      have hkj2 : k < j₂.val := List.mem_range.mp hk
      have hkn : k < n := lt_trans hkj2 j₂.isLt
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      by_cases hkc : k = cstar.val
      · exact Or.inl (Or.inl hkc)
      · by_cases hkj1 : k = j₁.val
        · exact Or.inl (Or.inr hkj1)
        · right
          intro heq
          have hmem := hτ_left ⟨k, hkn⟩ j₂ hkj2 heq (mem_filter.mpr ⟨mem_univ _, (hrow_spec j₂).mpr (Or.inr (Or.inr rfl))⟩)
          have hA2k : A2 ⟨r, hr_lt⟩ ⟨k, hkn⟩ = 1 := (mem_filter.mp hmem).2
          rcases (hrow_spec ⟨k, hkn⟩).mp hA2k with h | h | h
          · exact hkc (congrArg Fin.val h)
          · exact hkj1 (congrArg Fin.val h)
          · have := congrArg Fin.val h; (try dsimp at this); omega
    -- Forced-columns check
    have hforced_ok : (List.range n).all
        (fun k => k == cstar.val || k == j₁.val || k == j₂.val || 3 - st.deg.getD k 0 != rem + 1) = true := by
      rw [List.all_eq_true]
      intro k hk
      have hkn : k < n := List.mem_range.mp hk
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      by_cases h1 : k = cstar.val
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : k = j₁.val
        · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : k = j₂.val
          · exact Or.inl (Or.inr h3)
          · right
            have hA2rk0 : A2 ⟨r, hr_lt⟩ ⟨k, hkn⟩ = 0 := by
              have hne1 : A2 ⟨r, hr_lt⟩ ⟨k, hkn⟩ ≠ 1 := fun h => by
                rcases (hrow_spec ⟨k, hkn⟩).mp h with e | e | e
                · exact h1 (congrArg Fin.val e)
                · exact h2 (congrArg Fin.val e)
                · exact h3 (congrArg Fin.val e)
              have := hA2_cubic.1 ⟨r, hr_lt⟩ ⟨k, hkn⟩; omega
            have hdk : st.deg.getD k 0 = ∑ i : Fin n, if i.val < r then A2 i ⟨k, hkn⟩ else 0 := by
              rw [hDeg ⟨k, hkn⟩]
              exact sum_congr rfl fun i _ => by split_ifs with hi; exact (hA2_lt i hi ⟨k, hkn⟩).symm; rfl
            have hcol := hA2_cubic.2.2 ⟨k, hkn⟩
            have hsplit : ∑ i : Fin n, A2 i ⟨k, hkn⟩ =
                (∑ i : Fin n, if i.val < r then A2 i ⟨k, hkn⟩ else 0) +
                (∑ i : Fin n, if r < i.val then A2 i ⟨k, hkn⟩ else 0) := by
              rw [← sum_add_distrib]
              refine sum_congr rfl fun i _ => ?_
              by_cases hlt : i.val < r
              · have hng : ¬(r < i.val) := by omega
                simp [hlt, hng]
              · by_cases hgt : r < i.val
                · simp [hlt, hgt]
                · have hieq : i = ⟨r, hr_lt⟩ := Fin.ext (by omega)
                  subst hieq; simp [hA2rk0]
            have hgt_le : (∑ i : Fin n, if r < i.val then A2 i ⟨k, hkn⟩ else 0) ≤ rem := by
              calc (∑ i : Fin n, if r < i.val then A2 i ⟨k, hkn⟩ else 0)
                  ≤ ∑ i ∈ univ.filter (fun i : Fin n => r < i.val), 1 := by
                    rw [← sum_filter]; exact sum_le_sum fun i _ => hA2_cubic.1 i ⟨k, hkn⟩
                _ = (univ.filter (fun i : Fin n => r < i.val)).card := by simp
                _ = rem := by
                    have hc : (univ.filter (fun i : Fin n => i.val < r + 1)).card +
                        (univ.filter (fun i : Fin n => r < i.val)).card = n := by
                      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (p := fun i => i.val < r + 1)
                      simp only [card_univ, Fintype.card_fin] at this
                      have heq : univ.filter (fun i : Fin n => ¬i.val < r + 1) = univ.filter (fun i : Fin n => r < i.val) := by
                        ext i; simp only [mem_filter, mem_univ, true_and]; omega
                      rw [← heq]; exact this
                    have hltc : (univ.filter (fun i : Fin n => i.val < r + 1)).card = r + 1 := by
                      have : univ.filter (fun i : Fin n => i.val < r + 1) =
                          (Finset.range (r + 1)).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
                        ext i; simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach]
                        constructor
                        · intro hi; exact ⟨⟨i.val, mem_range.mpr hi⟩, Fin.ext rfl⟩
                        · rintro ⟨⟨u, hu⟩, hui⟩; rw [← hui]; exact mem_range.mp hu
                      rw [this, card_image_of_injective]
                      · simp
                      · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
                    omega
            omega
    -- C2 symmetries at r=2 and r=3, plus C2Extra for next step!
    have hC2_checks :
        (if mode == 2 && r == 2 then !((j₁.val == 3 || j₂.val == 3) && j₁.val != 2 && j₂.val != 2) else true) = true ∧
        (if mode == 2 && r == 3 then
          match st.prevRows with
          | (a2, b2, c2) :: _ =>
            let ov2 := (if a2 == 2 || b2 == 2 || c2 == 2 then 1 else 0) +
                       (if a2 == 3 || b2 == 3 || c2 == 3 then 1 else 0)
            let ov3 := (if j₁.val == 2 || j₂.val == 2 then 1 else 0) +
                       (if j₁.val == 3 || j₂.val == 3 then 1 else 0)
            decide (ov3 ≤ ov2)
          | [] => true
         else true) = true ∧
        C2Extra n mode (r + 1) A2 ((cstar.val, j₁.val, j₂.val) :: st.prevRows) := by
      by_cases hm2r2 : mode = 2 ∧ r = 2
      · obtain ⟨hm2, hr2⟩ := hm2r2
        unfold C2Extra at hC2_ρ
        simp only [hm2, hr2, and_self, ↓reduceIte] at hC2_ρ
        obtain ⟨h3n, hR0, hR1, hA20, hA31, hno3, hov⟩ := hC2_ρ
        -- τ fixes 0, 1, 2, 3!
        have hτ_entries : ∀ j : Fin n, A1 ⟨0, by omega⟩ (τ j) = A1 ⟨0, by omega⟩ j ∧
            A1 ⟨1, by omega⟩ (τ j) = A1 ⟨1, by omega⟩ j := by
          intro j
          have h0 := hA2_lt ⟨0, by omega⟩ (by omega) j
          have h1 := hA2_lt ⟨1, by omega⟩ (by omega) j
          rw [← hA1_lt ⟨0, by omega⟩ (by omega) j] at h0
          rw [← hA1_lt ⟨1, by omega⟩ (by omega) j] at h1
          exact ⟨h0, h1⟩
        have hτ2 : τ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
          have ⟨h0, h1⟩ := hτ_entries ⟨2, by omega⟩
          rw [(hR0.2.2.2.2.2.2 ⟨2, by omega⟩).mpr (Or.inr (Or.inr rfl))] at h0
          have h1_0 : A1 ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := by
            have hne1 : A1 ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 1 := fun h => by
              rcases (hR1.2.2.2.2.2.2 ⟨2, by omega⟩).mp h with e | e | e <;> simp at e
            have := hA1_cubic.1 ⟨1, by omega⟩ ⟨2, by omega⟩; omega
          rw [h1_0] at h1
          rcases (hR0.2.2.2.2.2.2 (τ ⟨2, by omega⟩)).mp h0 with e | e | e
          · have : A1 ⟨1, by omega⟩ (τ ⟨2, by omega⟩) = 1 := (hR1.2.2.2.2.2.2 _).mpr (Or.inl e)
            omega
          · have : A1 ⟨1, by omega⟩ (τ ⟨2, by omega⟩) = 1 := (hR1.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl e))
            omega
          · exact Fin.ext e
        have hτ3 : τ ⟨3, h3n⟩ = ⟨3, h3n⟩ := by
          have ⟨h0, h1⟩ := hτ_entries ⟨3, h3n⟩
          rw [(hR1.2.2.2.2.2.2 ⟨3, h3n⟩).mpr (Or.inr (Or.inr rfl))] at h1
          have h0_0 : A1 ⟨0, by omega⟩ ⟨3, h3n⟩ = 0 := by
            have hne1 : A1 ⟨0, by omega⟩ ⟨3, h3n⟩ ≠ 1 := fun h => by
              rcases (hR0.2.2.2.2.2.2 ⟨3, h3n⟩).mp h with e | e | e <;> simp at e
            have := hA1_cubic.1 ⟨0, by omega⟩ ⟨3, h3n⟩; omega
          rw [h0_0] at h0
          rcases (hR1.2.2.2.2.2.2 (τ ⟨3, h3n⟩)).mp h1 with e | e | e
          · have : A1 ⟨0, by omega⟩ (τ ⟨3, h3n⟩) = 1 := (hR0.2.2.2.2.2.2 _).mpr (Or.inl e)
            omega
          · have : A1 ⟨0, by omega⟩ (τ ⟨3, h3n⟩) = 1 := (hR0.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl e))
            omega
          · exact Fin.ext e
        have hc0 : cstar = ⟨0, by omega⟩ := by
          apply Fin.ext
          have hd0 : st.deg.getD 0 0 = 2 := by
            rw [hDeg ⟨0, by omega⟩, ← sum_filter]
            have hflt : univ.filter (fun i : Fin n => i.val < r) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
              ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
            rw [hflt, sum_pair (by intro h; have := congrArg Fin.val h; (try dsimp at this); omega)]
            rw [← hA1_lt ⟨0, by omega⟩ (by omega) _, ← hA1_lt ⟨1, by omega⟩ (by omega) _,
                (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl)]
          cases hdeg1_c : isDeg1 with
          | true =>
            simp only [hdeg1_c, ↓reduceIte] at hpick
            exact absurd hd0 (findFirstEq_none_aux st.deg 2 0 hpick.1 0 (by omega))
          | false =>
            simp only [hdeg1_c, Bool.false_eq_true, ↓reduceIte] at hpick
            obtain ⟨_, _, hcm⟩ := findFirstEq_some st.deg 2 cstar.val hpick
            by_contra hne; dsimp at hne
            exact hcm 0 (by omega) hd0
        have hτ0 : τ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [← hc0]; exact hτ_c
        have hτ1 : τ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
          have ⟨h0, h1⟩ := hτ_entries ⟨1, by omega⟩
          rw [(hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))] at h0
          rw [(hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))] at h1
          rcases (hR0.2.2.2.2.2.2 (τ ⟨1, by omega⟩)).mp h0 with e | e | e
          · have h01 : τ ⟨1, by omega⟩ = τ ⟨0, by omega⟩ := by rw [hτ0]; exact Fin.ext e
            have := τ.injective h01
            have := congrArg Fin.val this; (try dsimp at this); omega
          · exact Fin.ext e
          · have : A1 ⟨1, by omega⟩ (τ ⟨1, by omega⟩) = 0 := by
              have hne1 : A1 ⟨1, by omega⟩ (τ ⟨1, by omega⟩) ≠ 1 := fun h => by
                rcases (hR1.2.2.2.2.2.2 _).mp h with e' | e' | e' <;> omega
              have := hA1_cubic.1 ⟨1, by omega⟩ _; omega
            omega
        have hr_eq2 : (⟨r, hr_lt⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext hr2
        refine ⟨?_, ?_, ?_⟩
        · simp only [hm2, hr2, beq_self_eq_true, Bool.and_self, ↓reduceIte, Bool.not_eq_true',
            Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
          by_contra hbad
          push Not at hbad
          obtain ⟨⟨h3, hne2a⟩, hne2b⟩ := hbad
          have hA2_23 : A2 ⟨2, by omega⟩ ⟨3, h3n⟩ = 1 := by
            rw [← hr_eq2]; apply (hrow_spec ⟨3, h3n⟩).mpr
            rcases h3 with h3 | h3
            · exact Or.inr (Or.inl (Fin.ext h3.symm))
            · exact Or.inr (Or.inr (Fin.ext h3.symm))
          have hA2_22 : A2 ⟨2, by omega⟩ ⟨2, by omega⟩ = 0 := by
            have hne1 : A2 ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ 1 := fun h => by
              have h22_eq : A2 ⟨2, by omega⟩ ⟨2, by omega⟩ = A2 ⟨r, hr_lt⟩ ⟨2, by omega⟩ := by rw [hr_eq2]
              rw [h22_eq] at h
              rcases (hrow_spec ⟨2, by omega⟩).mp h with e | e | e
              · rw [hc0] at e; have := congrArg Fin.val e; (try dsimp at this); omega
              · exact hne2a (congrArg Fin.val e).symm
              · exact hne2b (congrArg Fin.val e).symm
            have := hA2_cubic.1 ⟨2, by omega⟩ ⟨2, by omega⟩; omega
          dsimp only [A2] at hA2_23 hA2_22
          rw [hτ3] at hA2_23; rw [hτ2] at hA2_22
          exact hno3 ⟨hA2_23, hA2_22⟩
        · simp [hm2, hr2]
        · unfold C2Extra
          have hne_2 : ¬(mode = 2 ∧ r + 1 = 2) := by omega
          have heq_3 : mode = 2 ∧ r + 1 = 3 := by omega
          simp only [hne_2, ↓reduceIte, heq_3]
          refine ⟨h3n, (cstar.val, j₁.val, j₂.val), st.prevRows, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
            have := hA2_lt ⟨0, by omega⟩ (by omega) j
            rw [← hA1_lt ⟨0, by omega⟩ (by omega) j] at this
            rw [this]; exact hR0.2.2.2.2.2.2 j
          · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
            have := hA2_lt ⟨1, by omega⟩ (by omega) j
            rw [← hA1_lt ⟨1, by omega⟩ (by omega) j] at this
            rw [this]; exact hR1.2.2.2.2.2.2 j
          · refine ⟨cstar.isLt, j₁.isLt, j₂.isLt, hj1_ne_c.symm, hj2_ne_c.symm, by omega, fun j => ?_⟩
            rw [← hr_eq2, hrow_spec j]; simp [Fin.ext_iff]
          · dsimp only [A2]; rw [hτ0]; exact hA20
          · dsimp only [A2]; rw [hτ1]; exact hA31
          · dsimp only [A2]; rw [hτ2, hτ3]; exact hov
      · by_cases hm2r3 : mode = 2 ∧ r = 3
        · obtain ⟨hm2, hr3⟩ := hm2r3
          unfold C2Extra at hC2_ρ
          simp only [hm2r2, ↓reduceIte, hm2, hr3, and_self] at hC2_ρ
          obtain ⟨h3n, ⟨a2, b2, c2⟩, rest, hprev_eq, hR0, hR1, hR2, hA20, hA31, hov⟩ := hC2_ρ
          have hτ_entries : ∀ j : Fin n, A1 ⟨0, by omega⟩ (τ j) = A1 ⟨0, by omega⟩ j ∧
              A1 ⟨1, by omega⟩ (τ j) = A1 ⟨1, by omega⟩ j := by
            intro j
            have h0 := hA2_lt ⟨0, by omega⟩ (by omega) j
            have h1 := hA2_lt ⟨1, by omega⟩ (by omega) j
            rw [← hA1_lt ⟨0, by omega⟩ (by omega) j] at h0
            rw [← hA1_lt ⟨1, by omega⟩ (by omega) j] at h1
            exact ⟨h0, h1⟩
          have hτ2 : τ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
            have ⟨h0, h1⟩ := hτ_entries ⟨2, by omega⟩
            rw [(hR0.2.2.2.2.2.2 ⟨2, by omega⟩).mpr (Or.inr (Or.inr rfl))] at h0
            have h1_0 : A1 ⟨1, by omega⟩ ⟨2, by omega⟩ = 0 := by
              have hne1 : A1 ⟨1, by omega⟩ ⟨2, by omega⟩ ≠ 1 := fun h => by
                rcases (hR1.2.2.2.2.2.2 ⟨2, by omega⟩).mp h with e | e | e <;> simp at e
              have := hA1_cubic.1 ⟨1, by omega⟩ ⟨2, by omega⟩; omega
            rw [h1_0] at h1
            rcases (hR0.2.2.2.2.2.2 (τ ⟨2, by omega⟩)).mp h0 with e | e | e
            · have : A1 ⟨1, by omega⟩ (τ ⟨2, by omega⟩) = 1 := (hR1.2.2.2.2.2.2 _).mpr (Or.inl e); omega
            · have : A1 ⟨1, by omega⟩ (τ ⟨2, by omega⟩) = 1 := (hR1.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl e)); omega
            · exact Fin.ext e
          have hτ3 : τ ⟨3, h3n⟩ = ⟨3, h3n⟩ := by
            have ⟨h0, h1⟩ := hτ_entries ⟨3, h3n⟩
            rw [(hR1.2.2.2.2.2.2 ⟨3, h3n⟩).mpr (Or.inr (Or.inr rfl))] at h1
            have h0_0 : A1 ⟨0, by omega⟩ ⟨3, h3n⟩ = 0 := by
              have hne1 : A1 ⟨0, by omega⟩ ⟨3, h3n⟩ ≠ 1 := fun h => by
                rcases (hR0.2.2.2.2.2.2 ⟨3, h3n⟩).mp h with e | e | e <;> simp at e
              have := hA1_cubic.1 ⟨0, by omega⟩ ⟨3, h3n⟩; omega
            rw [h0_0] at h0
            rcases (hR1.2.2.2.2.2.2 (τ ⟨3, h3n⟩)).mp h1 with e | e | e
            · have : A1 ⟨0, by omega⟩ (τ ⟨3, h3n⟩) = 1 := (hR0.2.2.2.2.2.2 _).mpr (Or.inl e); omega
            · have : A1 ⟨0, by omega⟩ (τ ⟨3, h3n⟩) = 1 := (hR0.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl e)); omega
            · exact Fin.ext e
          have hc1 : cstar = ⟨1, by omega⟩ := by
            -- row 2 cannot have 1 in col 1, so deg[0]=3, deg[1]=2 -> cstar = 1!
            have hA21 : A1 ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := by
              by_contra hnz
              have h1v : A1 ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by have := hA1_cubic.1 ⟨2, by omega⟩ ⟨1, by omega⟩; omega
              have hcol0 : ∀ i : Fin n, 3 ≤ i.val → A1 i ⟨0, by omega⟩ = 0 := by
                have hc0 := hA1_cubic.2.2 ⟨0, by omega⟩
                have hs := Finset.sum_sdiff (subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)))
                  (f := fun i => A1 i ⟨0, by omega⟩)
                have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A1 i ⟨0, by omega⟩ = 3 := by
                  rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                      (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl),
                      (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), hA20]
                rw [hpair, hc0] at hs
                have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A1 i ⟨0, by omega⟩ = 0 := by omega
                intro i hi
                exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
              have hcol1 : ∀ i : Fin n, 3 ≤ i.val → A1 i ⟨1, by omega⟩ = 0 := by
                have hc1' := hA1_cubic.2.2 ⟨1, by omega⟩
                have hs := Finset.sum_sdiff (subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)))
                  (f := fun i => A1 i ⟨1, by omega⟩)
                have hpair : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A1 i ⟨1, by omega⟩ = 3 := by
                  rw [sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                      (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)),
                      (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), h1v]
                rw [hpair, hc1'] at hs
                have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin n)), A1 i ⟨1, by omega⟩ = 0 := by omega
                intro i hi
                exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega, by omega⟩)
              unfold ModeCond at hA1_mc; simp only [hm2, ↓reduceIte] at hA1_mc
              obtain ⟨i, hi⟩ := hA1_mc.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro e; have := congrArg Fin.val e; (try dsimp at this); omega)
              by_cases hi3 : i.val < 3
              · have : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by simp only [Fin.ext_iff]; omega
                rcases this with rfl | rfl | rfl
                · exact hi (by rw [(hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                · exact hi (by rw [(hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
                · exact hi (by rw [hA20, h1v])
              · exact hi (by rw [hcol0 i (by omega), hcol1 i (by omega)])
            have hflt3 : univ.filter (fun i : Fin n => i.val < r) = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
              ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
            have hd0 : st.deg.getD 0 0 = 3 := by
              rw [hDeg ⟨0, by omega⟩, ← sum_filter, hflt3, sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                  ← hA1_lt ⟨0, by omega⟩ (by omega) _, ← hA1_lt ⟨1, by omega⟩ (by omega) _, ← hA1_lt ⟨2, by omega⟩ (by omega) _,
                  (hR0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hR1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), hA20]
            have hd1 : st.deg.getD 1 0 = 2 := by
              rw [hDeg ⟨1, by omega⟩, ← sum_filter, hflt3, sum_insert (by simp [Fin.ext_iff]), sum_pair (by simp [Fin.ext_iff]),
                  ← hA1_lt ⟨0, by omega⟩ (by omega) _, ← hA1_lt ⟨1, by omega⟩ (by omega) _, ← hA1_lt ⟨2, by omega⟩ (by omega) _,
                  (hR0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), (hR1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)), hA21]
            cases hdeg1_c : isDeg1 with
            | true =>
              simp only [hdeg1_c, ↓reduceIte] at hpick
              exact absurd hd1 (findFirstEq_none_aux st.deg 2 0 hpick.1 1 (by omega))
            | false =>
              simp only [hdeg1_c, Bool.false_eq_true, ↓reduceIte] at hpick
              obtain ⟨_, hcd, hcm⟩ := findFirstEq_some st.deg 2 cstar.val hpick
              apply Fin.ext
              by_contra hne; dsimp at hne
              by_cases h0 : cstar.val = 0
              · rw [h0, hd0] at hcd; omega
              · exact hcm 1 (by omega) hd1
          have hr_eq3 : (⟨r, hr_lt⟩ : Fin n) = ⟨3, h3n⟩ := Fin.ext hr3
          refine ⟨by simp [hm2, hr3], ?_, ?_⟩
          · simp only [hm2, hr3, beq_self_eq_true, Bool.and_self, ↓reduceIte, hprev_eq, decide_eq_true_eq]
            have h22 : A1 ⟨2, by omega⟩ ⟨2, by omega⟩ = if a2 == 2 || b2 == 2 || c2 == 2 then 1 else 0 := by
              by_cases h : a2 = 2 ∨ b2 = 2 ∨ c2 = 2
              · have hc : (a2 == 2 || b2 == 2 || c2 == 2) = true := by rcases h with rfl | rfl | rfl <;> simp
                rw [hc]; simp only [↓reduceIte]
                exact (hR2.2.2.2.2.2.2 ⟨2, by omega⟩).mpr (by rcases h with h | h | h <;> simp [h])
              · have hc : (a2 == 2 || b2 == 2 || c2 == 2) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
                rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hne1 : A1 ⟨2, by omega⟩ ⟨2, by omega⟩ ≠ 1 := fun hm => by
                  rcases (hR2.2.2.2.2.2.2 ⟨2, by omega⟩).mp hm with e | e | e <;> simp at e <;> tauto
                have := hA1_cubic.1 ⟨2, by omega⟩ ⟨2, by omega⟩; omega
            have h23 : A1 ⟨2, by omega⟩ ⟨3, h3n⟩ = if a2 == 3 || b2 == 3 || c2 == 3 then 1 else 0 := by
              by_cases h : a2 = 3 ∨ b2 = 3 ∨ c2 = 3
              · have hc : (a2 == 3 || b2 == 3 || c2 == 3) = true := by rcases h with rfl | rfl | rfl <;> simp
                rw [hc]; simp only [↓reduceIte]
                exact (hR2.2.2.2.2.2.2 ⟨3, h3n⟩).mpr (by rcases h with h | h | h <;> simp [h])
              · have hc : (a2 == 3 || b2 == 3 || c2 == 3) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
                rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hne1 : A1 ⟨2, by omega⟩ ⟨3, h3n⟩ ≠ 1 := fun hm => by
                  rcases (hR2.2.2.2.2.2.2 ⟨3, h3n⟩).mp hm with e | e | e <;> simp at e <;> tauto
                have := hA1_cubic.1 ⟨2, by omega⟩ ⟨3, h3n⟩; omega
            have h32 : A2 ⟨3, h3n⟩ ⟨2, by omega⟩ = if j₁.val == 2 || j₂.val == 2 then 1 else 0 := by
              by_cases h : j₁.val = 2 ∨ j₂.val = 2
              · have hc : (j₁.val == 2 || j₂.val == 2) = true := by rcases h with h | h <;> simp [h]
                rw [hc]; simp only [↓reduceIte]; rw [← hr_eq3]
                exact (hrow_spec ⟨2, by omega⟩).mpr (by rcases h with h | h; exact Or.inr (Or.inl (Fin.ext h.symm)); exact Or.inr (Or.inr (Fin.ext h.symm)))
              · have hc : (j₁.val == 2 || j₂.val == 2) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
                rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hne1 : A2 ⟨3, h3n⟩ ⟨2, by omega⟩ ≠ 1 := fun hm => by
                  rw [← hr_eq3] at hm
                  rcases (hrow_spec ⟨2, by omega⟩).mp hm with e | e | e
                  · rw [hc1] at e; have := congrArg Fin.val e; (try dsimp at this); omega
                  · exact h (Or.inl (congrArg Fin.val e).symm)
                  · exact h (Or.inr (congrArg Fin.val e).symm)
                have := hA2_cubic.1 ⟨3, h3n⟩ ⟨2, by omega⟩; omega
            have h33 : A2 ⟨3, h3n⟩ ⟨3, h3n⟩ = if j₁.val == 3 || j₂.val == 3 then 1 else 0 := by
              have h33_eq : A2 ⟨3, h3n⟩ ⟨3, h3n⟩ = A2 ⟨r, hr_lt⟩ ⟨3, h3n⟩ := by rw [hr_eq3]
              by_cases h : j₁.val = 3 ∨ j₂.val = 3
              · have hc : (j₁.val == 3 || j₂.val == 3) = true := by rcases h with h | h <;> simp [h]
                rw [hc]; simp only [↓reduceIte]; rw [h33_eq]
                exact (hrow_spec ⟨3, h3n⟩).mpr (by rcases h with h | h; exact Or.inr (Or.inl (Fin.ext h.symm)); exact Or.inr (Or.inr (Fin.ext h.symm)))
              · have hc : (j₁.val == 3 || j₂.val == 3) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
                rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hne1 : A2 ⟨3, h3n⟩ ⟨3, h3n⟩ ≠ 1 := fun hm => by
                  rw [h33_eq] at hm
                  rcases (hrow_spec ⟨3, h3n⟩).mp hm with e | e | e
                  · rw [hc1] at e; have := congrArg Fin.val e; (try dsimp at this); omega
                  · exact h (Or.inl (congrArg Fin.val e).symm)
                  · exact h (Or.inr (congrArg Fin.val e).symm)
                have := hA2_cubic.1 ⟨3, h3n⟩ ⟨3, h3n⟩; omega
            have hA2_32 : A2 ⟨3, h3n⟩ ⟨2, by omega⟩ = A1 ⟨3, h3n⟩ ⟨2, by omega⟩ := by dsimp [A2]; rw [hτ2]
            have hA2_33 : A2 ⟨3, h3n⟩ ⟨3, h3n⟩ = A1 ⟨3, h3n⟩ ⟨3, h3n⟩ := by dsimp [A2]; rw [hτ3]
            omega
          · unfold C2Extra
            simp only [show ¬(mode = 2 ∧ r + 1 = 2) by omega, show ¬(mode = 2 ∧ r + 1 = 3) by omega, ↓reduceIte]
        · refine ⟨?_, ?_, ?_⟩
          · have : (mode == 2 && r == 2) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
            simp [this]
          · have : (mode == 2 && r == 3) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; tauto
            simp [this]
          · unfold C2Extra
            have h1 : ¬(mode = 2 ∧ r + 1 = 2) := by omega
            have h2 : ¬(mode = 2 ∧ r + 1 = 3) := by omega
            simp only [h1, h2, ↓reduceIte]
    -- Pair-bound check
    have hpb_ok : (match st.pb with
        | none => true
        | some (ph, slo, shi) =>
          let a := ph.getD j₁.val 0
          let b := ph.getD j₂.val 0
          let clo := min a b
          let chi := max a b
          decide (slo < clo) || (slo == clo && decide (shi ≤ chi))) = true := by
      cases hpb : st.pb with
      | none => rfl
      | some x =>
        rcases x with ⟨ph, slo, shi⟩
        unfold PbCond at hPb_ρ
        rw [hpb] at hPb_ρ
        obtain ⟨_, c', hc'min, hc'deg, hc'A, hc'ord, hc'inv⟩ := hPb_ρ
        have hc_eq : c' = cstar := by
          cases hdeg1_c : isDeg1 with
          | true =>
            simp only [hdeg1_c, ↓reduceIte] at hpick
            exact absurd hc'deg (findFirstEq_none_aux st.deg 2 0 hpick.1 c'.val (by omega))
          | false =>
            simp only [hdeg1_c, Bool.false_eq_true, ↓reduceIte] at hpick
            obtain ⟨_, hcd, hcmin2⟩ := findFirstEq_some st.deg 2 cstar.val hpick
            apply Fin.ext
            by_contra hne
            by_cases hlt : c'.val < cstar.val
            · exact hcmin2 c'.val hlt hc'deg
            · exact hc'min cstar (by omega) hcd
        subst c'
        have h1_eq : ph.getD (τ j₁).val 0 = ph.getD j₁.val 0 := hc'inv (τ j₁) j₁ (hτ_hist j₁)
        have h2_eq : ph.getD (τ j₂).val 0 = ph.getD j₂.val 0 := hc'inv (τ j₂) j₂ (hτ_hist j₂)
        have hτj1_c : τ j₁ ≠ cstar := fun e => hj1c (τ.injective (e.trans hτ_c.symm))
        have hτj2_c : τ j₂ ≠ cstar := fun e => hj2c (τ.injective (e.trans hτ_c.symm))
        have hτ12 : τ j₁ ≠ τ j₂ := fun e => (by have := congrArg Fin.val (τ.injective e); (try dsimp at this); omega)
        have hord := hc'ord (τ j₁) (τ j₂) hτj1_c hτj2_c hτ12
          ((hrow_spec j₁).mpr (Or.inr (Or.inl rfl))) ((hrow_spec j₂).mpr (Or.inr (Or.inr rfl)))
        rw [h1_eq, h2_eq] at hord
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact hord
    -- Overlap check with prevRows
    have hov_ok : (if mode == 2 then st.prevRows.all (fun t => decide (overlap3 cstar.val j₁.val j₂.val t.1 t.2.1 t.2.2 < 3))
        else if mode == 1 then st.prevRows.all (fun t => decide (overlap3 cstar.val j₁.val j₂.val t.1 t.2.1 t.2.2 < 2))
        else true) = true := by
      split_ifs with hm2 hm1
      · have hm2' : mode = 2 := beq_iff_eq.mp hm2
        rw [List.all_eq_true]
        intro t ht
        obtain ⟨i, hir, htr⟩ := hPrev t ht
        have htr2 : IsRowTriple A2 i t := ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1,
          fun j => by rw [hA2_lt i hir j]; exact htr.2.2.2.2.2.2 j⟩
        have hov_eq := overlap3_eq_sum (A2 ⟨r, hr_lt⟩) (A2 i) (hA2_cubic.1 _) (hA2_cubic.1 _)
          cstar j₁ j₂ ⟨t.1, htr2.1⟩ ⟨t.2.1, htr2.2.1⟩ ⟨t.2.2, htr2.2.2.1⟩
          hj1c.symm hj2c.symm (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
          hrow_spec (fun j => by rw [htr2.2.2.2.2.2.2 j]; simp [Fin.ext_iff])
        unfold ModeCond at hA2_mc; simp only [hm2', ↓reduceIte] at hA2_mc
        have hlt := hA2_mc.1 ⟨r, hr_lt⟩ i (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
        exact decide_eq_true (by rw [hov_eq]; exact hlt)
      · have hm1' : mode = 1 := beq_iff_eq.mp hm1
        rw [List.all_eq_true]
        intro t ht
        obtain ⟨i, hir, htr⟩ := hPrev t ht
        have htr2 : IsRowTriple A2 i t := ⟨htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1,
          fun j => by rw [hA2_lt i hir j]; exact htr.2.2.2.2.2.2 j⟩
        have hov_eq := overlap3_eq_sum (A2 ⟨r, hr_lt⟩) (A2 i) (hA2_cubic.1 _) (hA2_cubic.1 _)
          cstar j₁ j₂ ⟨t.1, htr2.1⟩ ⟨t.2.1, htr2.2.1⟩ ⟨t.2.2, htr2.2.2.1⟩
          hj1c.symm hj2c.symm (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
          hrow_spec (fun j => by rw [htr2.2.2.2.2.2.2 j]; simp [Fin.ext_iff])
        unfold ModeCond at hA2_mc; simp only [hm1', show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hA2_mc
        have hlt := hA2_mc.1 ⟨r, hr_lt⟩ i (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
        exact decide_eq_true (by rw [hov_eq]; exact hlt)
      · rfl
    -- Build next state
    let nh := setBit3 st.hist r cstar.val j₁.val j₂.val
    let nd := inc3 st.deg cstar.val j₁.val j₂.val
    let np := stepKronecker st.p cstar.val j₁.val j₂.val
    let npb : Option (List ℕ × ℕ × ℕ) :=
      if isDeg1 then
        let a := st.hist.getD j₁.val 0
        let b := st.hist.getD j₂.val 0
        some (st.hist, min a b, max a b)
      else none
    let st' : State := ⟨nh, nd, (cstar.val, j₁.val, j₂.val) :: st.prevRows, np, npb⟩
    have hnh_len : nh.length = n := by rw [setBit3_length, hlenH]
    have hnd_len : nd.length = n := by rw [inc3_length, hlenD]
    have hnh_eq : ∀ j : Fin n, nh.getD j.val 0 = ∑ i : Fin n, if i.val < r + 1 then A2 i j * 2 ^ i.val else 0 := by
      intro j
      rw [getD_setBit3 st.hist r cstar.val j₁.val j₂.val j.val (by omega) (by omega) (by omega)
            hj1_ne_c.symm hj2_ne_c.symm (by omega), hHist j]
      have hlt_eq : (∑ i : Fin n, if i.val < r then A i j * 2 ^ i.val else 0) =
          ∑ i : Fin n, if i.val < r then A2 i j * 2 ^ i.val else 0 :=
        sum_congr rfl fun i _ => by split_ifs with hi; rw [hA2_lt i hi j]; rfl
      rw [hlt_eq]
      have hsplit : (∑ i : Fin n, if i.val < r + 1 then A2 i j * 2 ^ i.val else 0) =
          (∑ i : Fin n, if i.val < r then A2 i j * 2 ^ i.val else 0) + A2 ⟨r, hr_lt⟩ j * 2 ^ r := by
        have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
            insert ⟨r, hr_lt⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [← sum_filter, ← sum_filter, hflt, sum_insert (by simp), add_comm]
      rw [hsplit]
      congr 1
      by_cases hm : j.val = cstar.val ∨ j.val = j₁.val ∨ j.val = j₂.val
      · have h1 : A2 ⟨r, hr_lt⟩ j = 1 := (hrow_spec j).mpr (by rcases hm with h | h | h <;> simp [Fin.ext_iff, h])
        simp [hm, h1]
      · have h0 : A2 ⟨r, hr_lt⟩ j = 0 := by
          have hne1 : A2 ⟨r, hr_lt⟩ j ≠ 1 := fun h => by
            rcases (hrow_spec j).mp h with rfl | rfl | rfl <;> exact hm (by tauto)
          have := hA2_cubic.1 ⟨r, hr_lt⟩ j; omega
        simp [hm, h0]
    have hnd_eq : ∀ j : Fin n, nd.getD j.val 0 = ∑ i : Fin n, if i.val < r + 1 then A2 i j else 0 := by
      intro j
      rw [getD_inc3 st.deg cstar.val j₁.val j₂.val j.val (by omega) (by omega) (by omega)
            hj1_ne_c.symm hj2_ne_c.symm (by omega), hDeg j]
      have hlt_eq : (∑ i : Fin n, if i.val < r then A i j else 0) =
          ∑ i : Fin n, if i.val < r then A2 i j else 0 :=
        sum_congr rfl fun i _ => by split_ifs with hi; rw [hA2_lt i hi j]; rfl
      rw [hlt_eq]
      have hsplit : (∑ i : Fin n, if i.val < r + 1 then A2 i j else 0) =
          (∑ i : Fin n, if i.val < r then A2 i j else 0) + A2 ⟨r, hr_lt⟩ j := by
        have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
            insert ⟨r, hr_lt⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [← sum_filter, ← sum_filter, hflt, sum_insert (by simp), add_comm]
      rw [hsplit]
      congr 1
      by_cases hm : j.val = cstar.val ∨ j.val = j₁.val ∨ j.val = j₂.val
      · have h1 : A2 ⟨r, hr_lt⟩ j = 1 := (hrow_spec j).mpr (by rcases hm with h | h | h <;> simp [Fin.ext_iff, h])
        simp [hm, h1]
      · have h0 : A2 ⟨r, hr_lt⟩ j = 0 := by
          have hne1 : A2 ⟨r, hr_lt⟩ j ≠ 1 := fun h => by
            rcases (hrow_spec j).mp h with rfl | rfl | rfl <;> exact hm (by tauto)
          have := hA2_cubic.1 ⟨r, hr_lt⟩ j; omega
        simp [hm, h0]
    -- noDupCol check when mode ≤ 2
    have hnodup_ok : (mode ≤ 2 → noDupCol n nh nd cstar.val j₁.val j₂.val = true) := by
      intro hmle
      unfold noDupCol
      rw [List.all_eq_true]
      intro j hj
      have hjn : j < n := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl <;> omega
      split_ifs with hdj3
      · have hdj3' : nd.getD j 0 = 3 := beq_iff_eq.mp hdj3
        rw [List.all_eq_true]
        intro k hk
        have hkn : k < n := List.mem_range.mp hk
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
        by_cases hkj : k = j
        · exact Or.inl (Or.inl hkj)
        · by_cases hdk3 : nd.getD k 0 = 3
          · right
            intro hheq
            have hent := hist_eq_imp_entries_eq (by omega : r + 1 ≤ n) hA2_cubic.1 (j₁ := ⟨k, hkn⟩) (j₂ := ⟨j, hjn⟩)
              (by rw [← hnh_eq ⟨k, hkn⟩, ← hnh_eq ⟨j, hjn⟩, hheq])
            have hzero (u : Fin n) (hdu : nd.getD u.val 0 = 3) : ∀ i : Fin n, r + 1 ≤ i.val → A2 i u = 0 := by
              have hcol := hA2_cubic.2.2 u
              rw [hnd_eq u] at hdu
              have hsplit : ∑ i : Fin n, A2 i u =
                  (∑ i : Fin n, if i.val < r + 1 then A2 i u else 0) +
                  (∑ i : Fin n, if r + 1 ≤ i.val then A2 i u else 0) := by
                rw [← sum_add_distrib]
                refine sum_congr rfl fun i _ => by split_ifs <;> omega
              have hz : (∑ i : Fin n, if r + 1 ≤ i.val then A2 i u else 0) = 0 := by omega
              intro i hi
              have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (mem_univ _)
              simpa [hi] using this
            have hcol_eq : ∀ i : Fin n, A2 i ⟨k, hkn⟩ = A2 i ⟨j, hjn⟩ := fun i => by
              by_cases hi : i.val < r + 1
              · exact hent i hi
              · rw [hzero ⟨k, hkn⟩ hdk3 i (by omega), hzero ⟨j, hjn⟩ hdj3' i (by omega)]
            unfold ModeCond at hA2_mc
            by_cases hm2 : mode = 2
            · simp only [hm2, ↓reduceIte] at hA2_mc
              obtain ⟨i, hi⟩ := hA2_mc.2 ⟨k, hkn⟩ ⟨j, hjn⟩ (fun e => hkj (congrArg Fin.val e))
              exact hi (hcol_eq i)
            · by_cases hm1 : mode = 1
              · simp only [hm1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte] at hA2_mc
                obtain ⟨i, hi⟩ := hA2_mc.2 ⟨k, hkn⟩ ⟨j, hjn⟩ (fun e => hkj (congrArg Fin.val e))
                exact hi (hcol_eq i)
              · rcases hmode with h | h | h <;> omega
          · exact Or.inl (Or.inr hdk3)
      · rfl
    -- Show st' ∈ stepChildren n mode r (rem + 1) st
    have hmem_child : st' ∈ stepChildren n mode r (rem + 1) st := by
      unfold stepChildren
      simp only [hfeas, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hpick_val : (match findFirstEq st.deg 2 0 with
          | some c => some (c, false)
          | none => match findFirstEq st.deg 1 0 with | some c => some (c, true) | none => none) =
          some (cstar.val, isDeg1) := by
        cases hdeg1_c : isDeg1 with
        | false =>
          simp only [hdeg1_c, Bool.false_eq_true, ↓reduceIte] at hpick
          rw [hpick]
        | true =>
          simp only [hdeg1_c, ↓reduceIte] at hpick
          rw [hpick.1, hpick.2]
      rw [hpick_val]
      dsimp only
      rw [List.mem_flatMap]
      refine ⟨j₁.val, List.mem_range.mpr j₁.isLt, ?_⟩
      have hguard1 : (j₁.val == cstar.val || decide (st.deg.getD j₁.val 0 ≥ 3) ||
          !((List.range j₁.val).all (fun k => k == cstar.val || st.hist.getD k 0 != st.hist.getD j₁.val 0))) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.not_eq_false']
        exact ⟨⟨hj1_ne_c, by omega⟩, hj1_first⟩
      rw [hguard1]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
      refine ⟨j₂.val, List.mem_range'.mpr ⟨j₂.val - (j₁.val + 1), by omega, by omega⟩, ?_⟩
      have hpair_ok : pairOk n mode r (rem + 1) cstar.val st j₁.val j₂.val = true := by
        unfold pairOk
        rw [hj2_first, hforced_ok, hC2_checks.1, hC2_checks.2.1, hpb_ok, hov_ok]
        simp only [Bool.and_true, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨hj2_ne_c, hj2_deg⟩
      rw [hpair_ok]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hnd_guard : (decide (mode ≤ 2) && !noDupCol n nh nd cstar.val j₁.val j₂.val) = false := by
        by_cases hmle : mode ≤ 2
        · simp [hmle, hnodup_ok hmle]
        · simp [hmle]
      change st' ∈ (if (decide (mode ≤ 2) && !noDupCol n nh nd cstar.val j₁.val j₂.val) = true then [] else [st'])
      rw [hnd_guard]
      simp
    -- Verify Matches n mode (r + 1) A2 st'
    have hM' : Matches n mode (n - rem) A2 st' := by
      have hr1_eq : n - rem = r + 1 := by omega
      rw [hr1_eq]
      refine ⟨hnh_len, hnd_len, hnh_eq, hnd_eq, ?_, ?_, hC2_checks.2.2, ?_⟩
      · intro t ht
        simp only [st', List.mem_cons] at ht
        rcases ht with rfl | ht
        · refine ⟨⟨r, hr_lt⟩, by dsimp; omega, cstar.isLt, j₁.isLt, j₂.isLt, hj1_ne_c.symm, hj2_ne_c.symm, by dsimp; omega, fun j => ?_⟩
          rw [hrow_spec j]; simp [Fin.ext_iff]
        · obtain ⟨i, hir, htr⟩ := hPrev t ht
          exact ⟨i, by omega, htr.1, htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1,
            fun j => by rw [hA2_lt i hir j]; exact htr.2.2.2.2.2.2 j⟩
      · dsimp only [st', np]
        rw [stepKronecker_eq, hP]
        have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
            insert ⟨r, hr_lt⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hflt, prod_insert (by simp), mul_comm]
        congr 1
        · exact (sum_three_cols (A2 ⟨r, hr_lt⟩) (hA2_cubic.1 _) cstar j₁ j₂ hj1c.symm hj2c.symm
            (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega) hrow_spec (fun j => (2 ^ 16) ^ (2 ^ j.val))).symm
        · refine prod_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
          rw [hA2_lt i (mem_filter.mp hi).2 j]
      · dsimp only [PbCond, st', npb]
        cases hdeg1_c : isDeg1 with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          obtain ⟨hr1_lt, hAr1c, hord_r1⟩ := hDeg1_ρ hdeg1_c
          simp only [hdeg1_c, ↓reduceIte] at hpick
          obtain ⟨hno2, h1⟩ := hpick
          have hno2' := findFirstEq_none_aux st.deg 2 0 hno2
          obtain ⟨_, hcd1, hcmin1⟩ := findFirstEq_some st.deg 1 cstar.val h1
          refine ⟨hr1_lt, cstar, ?_, ?_, ?_, ?_, ?_⟩
          · intro j hjlt
            rw [getD_inc3 st.deg cstar.val j₁.val j₂.val j.val (by omega) (by omega) (by omega)
                  hj1_ne_c.symm hj2_ne_c.symm (by omega)]
            have hne2 := hno2' j.val (by omega)
            have hne1 := hcmin1 j.val hjlt
            split_ifs <;> omega
          · rw [getD_inc3 st.deg cstar.val j₁.val j₂.val cstar.val (by omega) (by omega) (by omega)
                  hj1_ne_c.symm hj2_ne_c.symm (by omega)]
            simp only [true_or, ↓reduceIte]
            omega
          · dsimp only [A2]; rw [hτ_c]; exact hAr1c
          · intro a b hac hbc hab hAa hAb
            have hτj1_c : τ j₁ ≠ cstar := fun e => hj1c (τ.injective (e.trans hτ_c.symm))
            have hτj2_c : τ j₂ ≠ cstar := fun e => hj2c (τ.injective (e.trans hτ_c.symm))
            have hτ12 : τ j₁ ≠ τ j₂ := fun e => by have := congrArg Fin.val (τ.injective e); (try dsimp at this); omega
            have hτa_c : τ a ≠ cstar := fun e => hac (τ.injective (e.trans hτ_c.symm))
            have hτb_c : τ b ≠ cstar := fun e => hbc (τ.injective (e.trans hτ_c.symm))
            have hτab : τ a ≠ τ b := fun e => hab (τ.injective e)
            have hord := hord_r1 (τ j₁) (τ j₂) (τ a) (τ b) hτj1_c hτj2_c hτ12
              ((hrow_spec j₁).mpr (Or.inr (Or.inl rfl))) ((hrow_spec j₂).mpr (Or.inr (Or.inr rfl)))
              hτa_c hτb_c hτab hAa hAb
            simpa only [hτ_hist j₁, hτ_hist j₂, hτ_hist a, hτ_hist b] using hord
          · intro u v hnh_uv
            have hent := hist_eq_imp_entries_eq (by omega : r + 1 ≤ n) hA2_cubic.1 (j₁ := u) (j₂ := v)
              (by rw [← hnh_eq u, ← hnh_eq v, hnh_uv])
            rw [hHist u, hHist v]
            refine sum_congr rfl fun i _ => ?_
            split_ifs with hi
            · rw [← hA2_lt i hi u, ← hA2_lt i hi v, hent i (by omega)]
            · rfl
    have htrue' : dfs n mode rem st' = true := List.all_eq_true.mp hstep_all st' hmem_child
    rw [← hperm_eq]
    exact dfs_sound n mode hn3 hn10 hmode rem (by omega) st' htrue' A2 hA2_cubic hA2_nc hA2_mc hM'

/-! ## Part 9: Initial state matching and C3 / C2 / C1 case setup -/

private lemma row_filter_card {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsCubic A) (i : Fin n) :
    (univ.filter (fun j : Fin n => A i j = 1)).card = 3 := by
  have hr := hA.2.1 i
  have h1 : ∑ j : Fin n, A i j = ∑ _j ∈ univ.filter (fun j : Fin n => A i j = 1), 1 := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin n => A i j = 1)]
    have hz : ∑ j ∈ univ.filter (fun j : Fin n => ¬A i j = 1), A i j = 0 :=
      sum_eq_zero fun j hj => by have := hA.1 i j; have := (mem_filter.mp hj).2; omega
    rw [hz, add_zero]
    exact sum_congr rfl fun j hj => (mem_filter.mp hj).2
  simp only [sum_const, smul_eq_mul, mul_one] at h1
  omega

private lemma col_filter_card {n : ℕ} {A : Fin n → Fin n → ℕ} (hA : IsCubic A) (j : Fin n) :
    (univ.filter (fun i : Fin n => A i j = 1)).card = 3 :=
  row_filter_card (isCubic_turn hA) j

private lemma sum_mul_eq_card_inter {n : ℕ} {A : Fin n → Fin n → ℕ} (hbit : ∀ i j, A i j ≤ 1)
    (i₁ i₂ : Fin n) :
    (∑ j : Fin n, A i₁ j * A i₂ j) =
      ((univ.filter (fun j : Fin n => A i₁ j = 1)) ∩ (univ.filter (fun j : Fin n => A i₂ j = 1))).card := by
  let S := (univ.filter (fun j : Fin n => A i₁ j = 1)) ∩ (univ.filter (fun j : Fin n => A i₂ j = 1))
  have h1 : ∑ j : Fin n, A i₁ j * A i₂ j = ∑ _j ∈ S, 1 := by
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin n => A i₁ j = 1 ∧ A i₂ j = 1)]
    have hSeq : univ.filter (fun j : Fin n => A i₁ j = 1 ∧ A i₂ j = 1) = S := by
      ext j; simp [S]
    rw [hSeq]
    have hz : ∑ j ∈ univ.filter (fun j : Fin n => ¬(A i₁ j = 1 ∧ A i₂ j = 1)), A i₁ j * A i₂ j = 0 :=
      sum_eq_zero fun j hj => by
        have hnot := (mem_filter.mp hj).2
        have hb1 := hbit i₁ j; have hb2 := hbit i₂ j
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h1 | h1 <;>
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb2 with h2 | h2 <;> simp [h1, h2] at hnot ⊢
    rw [hz, add_zero]
    exact sum_congr rfl fun j hj => by
      have h12 : A i₁ j = 1 ∧ A i₂ j = 1 := by simpa [S] using hj
      simp [h12.1, h12.2]
  simp only [sum_const, smul_eq_mul, mul_one] at h1
  exact h1

private lemma matches_mkInit_step {n r : ℕ} (hr : r < n) {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (st : State) (a b c : ℕ) (htr : IsRowTriple A ⟨r, hr⟩ (a, b, c))
    (hlenH : st.hist.length = n) (hlenD : st.deg.length = n)
    (hHist : ∀ j : Fin n, st.hist.getD j.val 0 = ∑ i : Fin n, if i.val < r then A i j * 2 ^ i.val else 0)
    (hDeg : ∀ j : Fin n, st.deg.getD j.val 0 = ∑ i : Fin n, if i.val < r then A i j else 0)
    (hPrev : ∀ t ∈ st.prevRows, ∃ i : Fin n, i.val < r ∧ IsRowTriple A i t)
    (hP : st.p = ∏ i ∈ univ.filter (fun i : Fin n => i.val < r), ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val)) :
    let st' : State := ⟨setBit3 st.hist r a b c, inc3 st.deg a b c, (a, b, c) :: st.prevRows,
      stepKronecker st.p a b c, none⟩
    st'.hist.length = n ∧ st'.deg.length = n ∧
    (∀ j : Fin n, st'.hist.getD j.val 0 = ∑ i : Fin n, if i.val < r + 1 then A i j * 2 ^ i.val else 0) ∧
    (∀ j : Fin n, st'.deg.getD j.val 0 = ∑ i : Fin n, if i.val < r + 1 then A i j else 0) ∧
    (∀ t ∈ st'.prevRows, ∃ i : Fin n, i.val < r + 1 ∧ IsRowTriple A i t) ∧
    st'.p = ∏ i ∈ univ.filter (fun i : Fin n => i.val < r + 1), ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val) := by
  dsimp only
  obtain ⟨ha, hb, hc, hab, hac, hbc, hsp⟩ := htr
  change a < n at ha; change b < n at hb; change c < n at hc
  refine ⟨by rw [setBit3_length, hlenH], by rw [inc3_length, hlenD], ?_, ?_, ?_, ?_⟩
  · intro j
    rw [getD_setBit3 st.hist r a b c j.val (by omega) (by omega) (by omega) hab hac hbc, hHist j]
    have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
        insert ⟨r, hr⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [← sum_filter, ← sum_filter, hflt, sum_insert (by simp), add_comm]
    congr 1
    by_cases hm : j.val = a ∨ j.val = b ∨ j.val = c
    · simp [hm, (hsp j).mpr hm]
    · have h0 : A ⟨r, hr⟩ j = 0 := by
        have hne1 : A ⟨r, hr⟩ j ≠ 1 := fun h => hm ((hsp j).mp h)
        have := hA.1 ⟨r, hr⟩ j; omega
      simp [hm, h0]
  · intro j
    rw [getD_inc3 st.deg a b c j.val (by omega) (by omega) (by omega) hab hac hbc, hDeg j]
    have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
        insert ⟨r, hr⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [← sum_filter, ← sum_filter, hflt, sum_insert (by simp), add_comm]
    congr 1
    by_cases hm : j.val = a ∨ j.val = b ∨ j.val = c
    · simp [hm, (hsp j).mpr hm]
    · have h0 : A ⟨r, hr⟩ j = 0 := by
        have hne1 : A ⟨r, hr⟩ j ≠ 1 := fun h => hm ((hsp j).mp h)
        have := hA.1 ⟨r, hr⟩ j; omega
      simp [hm, h0]
  · intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨⟨r, hr⟩, by dsimp; omega, ha, hb, hc, hab, hac, hbc, hsp⟩
    · obtain ⟨i, hi, hti⟩ := hPrev t ht
      exact ⟨i, by omega, hti⟩
  · rw [stepKronecker_eq, hP]
    have hflt : univ.filter (fun i : Fin n => i.val < r + 1) =
        insert ⟨r, hr⟩ (univ.filter (fun i : Fin n => i.val < r)) := by
      ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
    rw [hflt, prod_insert (by simp), mul_comm]
    congr 1
    exact (sum_three_cols (A ⟨r, hr⟩) (hA.1 _) ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
      (fun e => hab (congrArg Fin.val e)) (fun e => hac (congrArg Fin.val e)) (fun e => hbc (congrArg Fin.val e))
      (fun j => by rw [hsp j]; simp [Fin.ext_iff]) (fun j => (2 ^ 16) ^ (2 ^ j.val))).symm

private lemma matches_init0 {n : ℕ} (A : Fin n → Fin n → ℕ) :
    let st0 : State := ⟨List.replicate n 0, List.replicate n 0, [], 1, none⟩
    st0.hist.length = n ∧ st0.deg.length = n ∧
    (∀ j : Fin n, st0.hist.getD j.val 0 = ∑ i : Fin n, if i.val < 0 then A i j * 2 ^ i.val else 0) ∧
    (∀ j : Fin n, st0.deg.getD j.val 0 = ∑ i : Fin n, if i.val < 0 then A i j else 0) ∧
    (∀ t ∈ st0.prevRows, ∃ i : Fin n, i.val < 0 ∧ IsRowTriple A i t) ∧
    st0.p = ∏ i ∈ univ.filter (fun i : Fin n => i.val < 0), ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val) := by
  dsimp only
  refine ⟨by simp, by simp, fun j => by simp [getD_replicate], fun j => by simp [getD_replicate],
          fun _ h => by simp at h, by simp⟩

private lemma matches_initC3 {n : ℕ} (hn3 : 3 ≤ n) {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (h0 : IsRowTriple A ⟨0, by omega⟩ (0, 1, 2))
    (h1 : IsRowTriple A ⟨1, by omega⟩ (0, 1, 2)) :
    Matches n 3 2 A (initC3 n) := by
  have m0 := matches_init0 A
  have m1 := matches_mkInit_step (by omega : 0 < n) hA _ 0 1 2 h0 m0.1 m0.2.1 m0.2.2.1 m0.2.2.2.1 m0.2.2.2.2.1 m0.2.2.2.2.2
  have m2 := matches_mkInit_step (by omega : 1 < n) hA _ 0 1 2 h1 m1.1 m1.2.1 m1.2.2.1 m1.2.2.2.1 m1.2.2.2.2.1 m1.2.2.2.2.2
  exact ⟨m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1, m2.2.2.2.2.1, m2.2.2.2.2.2, by simp [C2Extra], by trivial⟩

private lemma matches_initC2 {n : ℕ} (hn4 : 4 ≤ n) {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (h0 : IsRowTriple A ⟨0, by omega⟩ (0, 1, 2))
    (h1 : IsRowTriple A ⟨1, by omega⟩ (0, 1, 3))
    (hA20 : A ⟨2, by omega⟩ ⟨0, by omega⟩ = 1)
    (hA31 : A ⟨3, by omega⟩ ⟨1, by omega⟩ = 1)
    (hno3 : ¬(A ⟨2, by omega⟩ ⟨3, by omega⟩ = 1 ∧ A ⟨2, by omega⟩ ⟨2, by omega⟩ = 0))
    (hov : A ⟨3, by omega⟩ ⟨2, by omega⟩ + A ⟨3, by omega⟩ ⟨3, by omega⟩ ≤
           A ⟨2, by omega⟩ ⟨2, by omega⟩ + A ⟨2, by omega⟩ ⟨3, by omega⟩) :
    Matches n 2 2 A (initC2 n) := by
  have m0 := matches_init0 A
  have m1 := matches_mkInit_step (by omega : 0 < n) hA _ 0 1 2 h0 m0.1 m0.2.1 m0.2.2.1 m0.2.2.2.1 m0.2.2.2.2.1 m0.2.2.2.2.2
  have m2 := matches_mkInit_step (by omega : 1 < n) hA _ 0 1 3 h1 m1.1 m1.2.1 m1.2.2.1 m1.2.2.2.1 m1.2.2.2.2.1 m1.2.2.2.2.2
  refine ⟨m2.1, m2.2.1, m2.2.2.1, m2.2.2.2.1, m2.2.2.2.2.1, m2.2.2.2.2.2, ?_, by trivial⟩
  unfold C2Extra
  simp only [eq_self_iff_true, and_self, ↓reduceIte]
  exact ⟨by omega, h0, h1, hA20, hA31, hno3, hov⟩

private lemma matches_initC1 {n : ℕ} (hn7 : 7 ≤ n) {A : Fin n → Fin n → ℕ} (hA : IsCubic A)
    (h0 : IsRowTriple A ⟨0, by omega⟩ (0, 1, 2))
    (h1 : IsRowTriple A ⟨1, by omega⟩ (0, 3, 4))
    (h2 : IsRowTriple A ⟨2, by omega⟩ (0, 5, 6)) :
    Matches n 1 3 A (initC1 n) := by
  have m0 := matches_init0 A
  have m1 := matches_mkInit_step (by omega : 0 < n) hA _ 0 1 2 h0 m0.1 m0.2.1 m0.2.2.1 m0.2.2.2.1 m0.2.2.2.2.1 m0.2.2.2.2.2
  have m2 := matches_mkInit_step (by omega : 1 < n) hA _ 0 3 4 h1 m1.1 m1.2.1 m1.2.2.1 m1.2.2.2.1 m1.2.2.2.2.1 m1.2.2.2.2.2
  have m3 := matches_mkInit_step (by omega : 2 < n) hA _ 0 5 6 h2 m2.1 m2.2.1 m2.2.2.1 m2.2.2.2.1 m2.2.2.2.2.1 m2.2.2.2.2.2
  exact ⟨m3.1, m3.2.1, m3.2.2.1, m3.2.2.2.1, m3.2.2.2.2.1, m3.2.2.2.2.2, by simp [C2Extra], by trivial⟩

private lemma card_eq_three_iff {α : Type} [DecidableEq α] {s : Finset α} (hs : s.card = 3) :
    ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ s = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have he : (s.erase a).card = 2 := by rw [card_erase_of_mem ha, hs]
  obtain ⟨b, c, hbc, hEq⟩ := Finset.card_eq_two.mp he
  have hb : b ∈ s.erase a := by rw [hEq]; simp
  have hc : c ∈ s.erase a := by rw [hEq]; simp
  refine ⟨a, b, c, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm, hbc, ?_⟩
  rw [← insert_erase ha, hEq]

set_option maxHeartbeats 2000000 in
private lemma connected_case_reduction {n : ℕ} (hn3 : 3 ≤ n) (hn10 : n ≤ 10)
    (hc3 : dfs n 3 (n - 2) (initC3 n) = true)
    (hc2 : 4 ≤ n → dfs n 2 (n - 2) (initC2 n) = true)
    (hc1 : 7 ≤ n → dfs n 1 (n - 3) (initC1 n) = true)
    {A : Fin n → Fin n → ℕ} (hA : IsCubic A) (hnc : NoCut A) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ∈ values n := by
  -- Helper for Case 3 when two distinct rows are identical
  have handle_dup_rows : ∀ (B : Fin n → Fin n → ℕ), IsCubic B → NoCut B →
      (∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ ∀ j, B i₁ j = B i₂ j) →
      (∑ σ : Equiv.Perm (Fin n), ∏ i, B i (σ i)) ∈ values n := by
    intro B hB hBnc ⟨i₁, i₂, hi12, hreq⟩
    let fR : Fin 2 → Fin n := ![i₁, i₂]
    have hfR : Function.Injective fR := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [fR] at hab ⊢
      · exact absurd hab hi12
      · exact absurd hab.symm hi12
    obtain ⟨ρ, hρ⟩ := exists_perm_of_inj 2 (by omega) fR hfR
    obtain ⟨c₀, c₁, c₂, h01, h02, h12, hSeq⟩ := card_eq_three_iff (row_filter_card hB i₁)
    let fC : Fin 3 → Fin n := ![c₀, c₁, c₂]
    have hfC : Function.Injective fC := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [fC] at hab ⊢ <;>
        first | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12 |
                exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12
    obtain ⟨τ, hτ⟩ := exists_perm_of_inj 3 (by omega) fC hfC
    let M : Fin n → Fin n → ℕ := fun i j => B (ρ i) (τ j)
    have hM : IsCubic M := isCubic_relabel hB ρ τ
    have hMnc : NoCut M := noCut_relabel hBnc ρ τ
    have hρ0 : ρ ⟨0, by omega⟩ = i₁ := by have := hρ ⟨0, by decide⟩; simpa [fR] using this
    have hρ1 : ρ ⟨1, by omega⟩ = i₂ := by have := hρ ⟨1, by decide⟩; simpa [fR] using this
    have hτ0 : τ ⟨0, by omega⟩ = c₀ := by have := hτ ⟨0, by decide⟩; simpa [fC] using this
    have hτ1 : τ ⟨1, by omega⟩ = c₁ := by have := hτ ⟨1, by decide⟩; simpa [fC] using this
    have hτ2 : τ ⟨2, by omega⟩ = c₂ := by have := hτ ⟨2, by decide⟩; simpa [fC] using this
    have hrowM : ∀ j : Fin n, B i₁ (τ j) = 1 ↔ j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
      intro j
      have : B i₁ (τ j) = 1 ↔ τ j ∈ univ.filter (fun u : Fin n => B i₁ u = 1) := by simp
      rw [this, hSeq]
      simp only [mem_insert, mem_singleton, ← hτ0, ← hτ1, ← hτ2, τ.injective.eq_iff, Fin.ext_iff]
    have hR0 : IsRowTriple M ⟨0, by omega⟩ (0, 1, 2) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => by
        dsimp [M]; rw [hρ0]; exact hrowM j⟩
    have hR1 : IsRowTriple M ⟨1, by omega⟩ (0, 1, 2) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => by
        dsimp [M]; rw [hρ1, ← hreq]; exact hrowM j⟩
    rw [← relabel B ρ τ]
    have hrem : n - (n - 2) = 2 := by omega
    exact dfs_sound n 3 hn3 hn10 (Or.inr (Or.inr rfl)) (n - 2) (le_refl _) (initC3 n) hc3 M hM hMnc
      (by simp [ModeCond]) (by rw [hrem]; exact matches_initC3 hn3 hM hR0 hR1)
  -- Case split: duplicate rows, duplicate cols, overlap 2, or overlap ≤ 1
  by_cases hdupR : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ ∀ j, A i₁ j = A i₂ j
  · exact handle_dup_rows A hA hnc hdupR
  by_cases hdupC : ∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ ∀ i, A i j₁ = A i j₂
  · rw [← turn A]
    exact handle_dup_rows (fun i j => A j i) (isCubic_turn hA) (noCut_turn hnc) hdupC
  have hdistR : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∃ j, A i₁ j ≠ A i₂ j := by
    intro i₁ i₂ hne; by_contra h; push Not at h; exact hdupR ⟨i₁, i₂, hne, h⟩
  have hdistC : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → ∃ i, A i j₁ ≠ A i j₂ := by
    intro j₁ j₂ hne; by_contra h; push Not at h; exact hdupC ⟨j₁, j₂, hne, h⟩
  have hlt3 : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∑ j : Fin n, A i₁ j * A i₂ j < 3 := by
    intro i₁ i₂ hne
    rw [sum_mul_eq_card_inter hA.1 i₁ i₂]
    let S₁ := univ.filter (fun j : Fin n => A i₁ j = 1)
    let S₂ := univ.filter (fun j : Fin n => A i₂ j = 1)
    have h1 : S₁.card = 3 := row_filter_card hA i₁
    have h2 : S₂.card = 3 := row_filter_card hA i₂
    have hle : (S₁ ∩ S₂).card ≤ 3 := by rw [← h1]; exact card_le_card inter_subset_left
    by_contra hge
    have heq3 : (S₁ ∩ S₂).card = 3 := by omega
    have hS1 : S₁ ∩ S₂ = S₁ := eq_of_subset_of_card_le inter_subset_left (by omega)
    have hS2 : S₁ ∩ S₂ = S₂ := eq_of_subset_of_card_le inter_subset_right (by omega)
    have hSS : S₁ = S₂ := hS1.symm.trans hS2
    obtain ⟨j, hj⟩ := hdistR i₁ i₂ hne
    have hm : j ∈ S₁ ↔ j ∈ S₂ := by rw [hSS]
    simp only [S₁, S₂, mem_filter, mem_univ, true_and] at hm
    have hb1 := hA.1 i₁ j; have hb2 := hA.1 i₂ j
    by_cases h1j : A i₁ j = 1
    · exact hj (by rw [h1j, hm.mp h1j])
    · have h2j : A i₂ j ≠ 1 := fun h => h1j (hm.mpr h)
      omega
  by_cases hov2 : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧ 2 ≤ ∑ j : Fin n, A i₁ j * A i₂ j
  · -- Case C2!
    obtain ⟨i₁, i₂, hi12, hge2⟩ := hov2
    have hlt := hlt3 i₁ i₂ hi12
    rw [sum_mul_eq_card_inter hA.1 i₁ i₂] at hge2 hlt
    let S₁ := univ.filter (fun j : Fin n => A i₁ j = 1)
    let S₂ := univ.filter (fun j : Fin n => A i₂ j = 1)
    have hS1c : S₁.card = 3 := row_filter_card hA i₁
    have hS2c : S₂.card = 3 := row_filter_card hA i₂
    have hIc : (S₁ ∩ S₂).card = 2 := by omega
    obtain ⟨c₀, c₁, hc01, hIeq⟩ := Finset.card_eq_two.mp hIc
    have hD1c : (S₁ \ S₂).card = 1 := by
      have := card_sdiff_add_card_inter S₁ S₂; omega
    have hD2c : (S₂ \ S₁).card = 1 := by
      have := card_sdiff_add_card_inter S₂ S₁; rw [inter_comm] at this; omega
    obtain ⟨c₂, hD1eq⟩ := Finset.card_eq_one.mp hD1c
    obtain ⟨c₃, hD2eq⟩ := Finset.card_eq_one.mp hD2c
    have hc0_I : c₀ ∈ S₁ ∩ S₂ := by rw [hIeq]; simp
    have hc1_I : c₁ ∈ S₁ ∩ S₂ := by rw [hIeq]; simp
    have hc2_D : c₂ ∈ S₁ \ S₂ := by rw [hD1eq]; simp
    have hc3_D : c₃ ∈ S₂ \ S₁ := by rw [hD2eq]; simp
    have hc02 : c₀ ≠ c₂ := fun e => by rw [e] at hc0_I; exact (mem_sdiff.mp hc2_D).2 (mem_inter.mp hc0_I).2
    have hc12 : c₁ ≠ c₂ := fun e => by rw [e] at hc1_I; exact (mem_sdiff.mp hc2_D).2 (mem_inter.mp hc1_I).2
    have hc03 : c₀ ≠ c₃ := fun e => by rw [e] at hc0_I; exact (mem_sdiff.mp hc3_D).2 (mem_inter.mp hc0_I).1
    have hc13 : c₁ ≠ c₃ := fun e => by rw [e] at hc1_I; exact (mem_sdiff.mp hc3_D).2 (mem_inter.mp hc1_I).1
    have hc23 : c₂ ≠ c₃ := fun e => by rw [e] at hc2_D; exact (mem_sdiff.mp hc3_D).2 (mem_sdiff.mp hc2_D).1
    have hn4 : 4 ≤ n := by
      have hcard : ({c₀, c₁, c₂, c₃} : Finset (Fin n)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hc01, hc02, hc03]),
            card_insert_of_notMem (by simp [hc12, hc13]),
            card_pair hc23]
      have hle := Finset.card_le_univ ({c₀, c₁, c₂, c₃} : Finset (Fin n))
      rw [hcard, Fintype.card_fin] at hle; exact hle
    have hS1_eq : S₁ = {c₀, c₁, c₂} := by
      rw [← sdiff_union_inter S₁ S₂, hD1eq, hIeq]; ext x; simp; tauto
    have hS2_eq : S₂ = {c₀, c₁, c₃} := by
      rw [← sdiff_union_inter S₂ S₁, inter_comm, hD2eq, hIeq]; ext x; simp; tauto
    let fR : Fin 2 → Fin n := ![i₁, i₂]
    have hfR : Function.Injective fR := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [fR] at hab ⊢
      · exact absurd hab hi12
      · exact absurd hab.symm hi12
    obtain ⟨ρ₀, hρ₀⟩ := exists_perm_of_inj 2 (by omega) fR hfR
    let fC : Fin 4 → Fin n := ![c₀, c₁, c₂, c₃]
    have hfC : Function.Injective fC := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [fC] at hab ⊢ <;>
        first | exact absurd hab hc01 | exact absurd hab hc02 | exact absurd hab hc03 |
                exact absurd hab hc12 | exact absurd hab hc13 | exact absurd hab hc23 |
                exact absurd hab.symm hc01 | exact absurd hab.symm hc02 | exact absurd hab.symm hc03 |
                exact absurd hab.symm hc12 | exact absurd hab.symm hc13 | exact absurd hab.symm hc23
    obtain ⟨τ₀, hτ₀⟩ := exists_perm_of_inj 4 hn4 fC hfC
    let B0 : Fin n → Fin n → ℕ := fun i j => A (ρ₀ i) (τ₀ j)
    have hB0 : IsCubic B0 := isCubic_relabel hA ρ₀ τ₀
    have hB0nc : NoCut B0 := noCut_relabel hnc ρ₀ τ₀
    have hB0mc : ModeCond n 2 B0 := modeCond_relabel (by unfold ModeCond; simp; exact ⟨hlt3, hdistC⟩) ρ₀ τ₀
    have hB0_R0 : IsRowTriple B0 ⟨0, by omega⟩ (0, 1, 2) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
      dsimp [B0]; rw [hρ₀ ⟨0, by decide⟩]
      have : A i₁ (τ₀ j) = 1 ↔ τ₀ j ∈ S₁ := by simp [S₁]
      rw [this, hS1_eq, ← hτ₀ ⟨0, by decide⟩, ← hτ₀ ⟨1, by decide⟩, ← hτ₀ ⟨2, by decide⟩]
      simp [mem_insert, mem_singleton, τ₀.injective.eq_iff, Fin.ext_iff]
    have hB0_R1 : IsRowTriple B0 ⟨1, by omega⟩ (0, 1, 3) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
      dsimp [B0]; rw [hρ₀ ⟨1, by decide⟩]
      have : A i₂ (τ₀ j) = 1 ↔ τ₀ j ∈ S₂ := by simp [S₂]
      rw [this, hS2_eq, ← hτ₀ ⟨0, by decide⟩, ← hτ₀ ⟨1, by decide⟩, ← hτ₀ ⟨3, by decide⟩]
      simp [mem_insert, mem_singleton, τ₀.injective.eq_iff, Fin.ext_iff]
    -- Find unique third rows r0 (on col 0) and r1 (on col 1) with r0, r1 ≥ 2 and r0 ≠ r1
    have hlt_col (c : Fin n) (h0 : B0 ⟨0, by omega⟩ c = 1) (h1 : B0 ⟨1, by omega⟩ c = 1) :
        (∑ i : Fin n, if i.val < 2 then B0 i c else 0) < 3 := by
      have hflt : univ.filter (fun i : Fin n => i.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]; omega
      rw [← sum_filter, hflt, sum_pair (by simp [Fin.ext_iff]), h0, h1]; decide
    obtain ⟨r₀, hr0_ge, hB0_r0⟩ := exists_row_ge_with_one (hB0.2.2 ⟨0, by omega⟩)
      (hlt_col ⟨0, by omega⟩ ((hB0_R0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl))
                             ((hB0_R1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl))) (fun i => hB0.1 i _)
    obtain ⟨r₁, hr1_ge, hB0_r1⟩ := exists_row_ge_with_one (hB0.2.2 ⟨1, by omega⟩)
      (hlt_col ⟨1, by omega⟩ ((hB0_R0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)))
                             ((hB0_R1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl)))) (fun i => hB0.1 i _)
    have hr01_ne : r₀ ≠ r₁ := by
      intro heq; subst heq
      have hcol_zero (c : Fin n) (h0 : B0 ⟨0, by omega⟩ c = 1) (h1 : B0 ⟨1, by omega⟩ c = 1) (hr : B0 r₀ c = 1) :
          ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → i ≠ ⟨1, by omega⟩ → i ≠ r₀ → B0 i c = 0 := by
        have hS : ({⟨0, by omega⟩, ⟨1, by omega⟩, r₀} : Finset (Fin n)) ⊆ univ := subset_univ _
        have hs := Finset.sum_sdiff hS (f := fun i => B0 i c)
        have h3 : ∑ i ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, r₀} : Finset (Fin n)), B0 i c = 3 := by
          rw [sum_insert (by simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]; exact ⟨by omega, by omega⟩), sum_pair (by intro e; have := congrArg Fin.val e; (try dsimp at this); omega), h0, h1, hr]
        rw [h3, hB0.2.2 c] at hs
        have hz : ∑ i ∈ univ \ ({⟨0, by omega⟩, ⟨1, by omega⟩, r₀} : Finset (Fin n)), B0 i c = 0 := by omega
        intro i hi0 hi1 hir
        exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (by simp [hi0, hi1, hir])
      unfold ModeCond at hB0mc; simp only [↓reduceIte] at hB0mc
      obtain ⟨i, hi⟩ := hB0mc.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
      by_cases h0 : i = ⟨0, by omega⟩
      · subst h0; exact hi (by rw [(hB0_R0.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hB0_R0.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
      · by_cases h1 : i = ⟨1, by omega⟩
        · subst h1; exact hi (by rw [(hB0_R1.2.2.2.2.2.2 ⟨0, by omega⟩).mpr (Or.inl rfl), (hB0_R1.2.2.2.2.2.2 ⟨1, by omega⟩).mpr (Or.inr (Or.inl rfl))])
        · by_cases hr : i = r₀
          · subst hr; exact hi (by rw [hB0_r0, hB0_r1])
          · exact hi (by rw [hcol_zero ⟨0, by omega⟩ ((hB0_R0.2.2.2.2.2.2 _).mpr (Or.inl rfl)) ((hB0_R1.2.2.2.2.2.2 _).mpr (Or.inl rfl)) hB0_r0 i h0 h1 hr,
                             hcol_zero ⟨1, by omega⟩ ((hB0_R0.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl rfl))) ((hB0_R1.2.2.2.2.2.2 _).mpr (Or.inr (Or.inl rfl))) hB0_r1 i h0 h1 hr])
    -- Step 2a: Swap col 0 ↔ col 1 if needed so ov(r1) ≤ ov(r0)
    have hstep1 : ∃ (B1 : Fin n → Fin n → ℕ) (s₀ s₁ : Fin n),
        IsCubic B1 ∧ NoCut B1 ∧ ModeCond n 2 B1 ∧
        (∑ σ : Equiv.Perm (Fin n), ∏ i, B1 i (σ i)) = (∑ σ : Equiv.Perm (Fin n), ∏ i, B0 i (σ i)) ∧
        IsRowTriple B1 ⟨0, by omega⟩ (0, 1, 2) ∧ IsRowTriple B1 ⟨1, by omega⟩ (0, 1, 3) ∧
        s₀ ≠ s₁ ∧ 2 ≤ s₀.val ∧ 2 ≤ s₁.val ∧
        B1 s₀ ⟨0, by omega⟩ = 1 ∧ B1 s₁ ⟨1, by omega⟩ = 1 ∧
        B1 s₁ ⟨2, by omega⟩ + B1 s₁ ⟨3, by omega⟩ ≤ B1 s₀ ⟨2, by omega⟩ + B1 s₀ ⟨3, by omega⟩ := by
      by_cases hov : B0 r₁ ⟨2, by omega⟩ + B0 r₁ ⟨3, by omega⟩ ≤ B0 r₀ ⟨2, by omega⟩ + B0 r₀ ⟨3, by omega⟩
      · exact ⟨B0, r₀, r₁, hB0, hB0nc, hB0mc, rfl, hB0_R0, hB0_R1, hr01_ne, hr0_ge, hr1_ge, hB0_r0, hB0_r1, hov⟩
      · let sw01 : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        let B1 : Fin n → Fin n → ℕ := fun i j => B0 i (sw01 j)
        have hsw2 : sw01 ⟨2, by omega⟩ = ⟨2, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hsw3 : sw01 ⟨3, by omega⟩ = ⟨3, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        refine ⟨B1, r₁, r₀, isCubic_relabel hB0 (Equiv.refl _) sw01, noCut_relabel hB0nc (Equiv.refl _) sw01,
          modeCond_relabel hB0mc (Equiv.refl _) sw01, relabel B0 (Equiv.refl _) sw01, ?_, ?_,
          hr01_ne.symm, hr1_ge, hr0_ge, by simp [B1, sw01, hB0_r1], by simp [B1, sw01, hB0_r0], by simp only [B1, hsw2, hsw3]; omega⟩
        · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
          dsimp [B1]; rw [hB0_R0.2.2.2.2.2.2 (sw01 j)]
          by_cases h0 : j = ⟨0, by omega⟩
          · subst h0; simp [sw01]
          · by_cases h1 : j = ⟨1, by omega⟩
            · subst h1; simp [sw01]
            · simp [sw01, Equiv.swap_apply_of_ne_of_ne h0 h1]
        · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
          dsimp [B1]; rw [hB0_R1.2.2.2.2.2.2 (sw01 j)]
          by_cases h0 : j = ⟨0, by omega⟩
          · subst h0; simp [sw01]
          · by_cases h1 : j = ⟨1, by omega⟩
            · subst h1; simp [sw01]
            · simp [sw01, Equiv.swap_apply_of_ne_of_ne h0 h1]
    obtain ⟨B1, s₀, s₁, hB1, hB1nc, hB1mc, hB1p, hB1_R0, hB1_R1, hs01, hs0_ge, hs1_ge, hB1_s0, hB1_s1, hB1_ov⟩ := hstep1
    -- Step 2b: Swap (row 0 ↔ row 1) and (col 2 ↔ col 3) if B1 s₀ 3 = 1 ∧ B1 s₀ 2 = 0
    have hstep2 : ∃ (B2 : Fin n → Fin n → ℕ),
        IsCubic B2 ∧ NoCut B2 ∧ ModeCond n 2 B2 ∧
        (∑ σ : Equiv.Perm (Fin n), ∏ i, B2 i (σ i)) = (∑ σ : Equiv.Perm (Fin n), ∏ i, B1 i (σ i)) ∧
        IsRowTriple B2 ⟨0, by omega⟩ (0, 1, 2) ∧ IsRowTriple B2 ⟨1, by omega⟩ (0, 1, 3) ∧
        B2 s₀ ⟨0, by omega⟩ = 1 ∧ B2 s₁ ⟨1, by omega⟩ = 1 ∧
        ¬(B2 s₀ ⟨3, by omega⟩ = 1 ∧ B2 s₀ ⟨2, by omega⟩ = 0) ∧
        B2 s₁ ⟨2, by omega⟩ + B2 s₁ ⟨3, by omega⟩ ≤ B2 s₀ ⟨2, by omega⟩ + B2 s₀ ⟨3, by omega⟩ := by
      by_cases hbad : B1 s₀ ⟨3, by omega⟩ = 1 ∧ B1 s₀ ⟨2, by omega⟩ = 0
      · let swR : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        let swC : Equiv.Perm (Fin n) := Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
        let B2 : Fin n → Fin n → ℕ := fun i j => B1 (swR i) (swC j)
        have hswR_s0 : swR s₀ = s₀ := Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega) (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
        have hswR_s1 : swR s₁ = s₁ := Equiv.swap_apply_of_ne_of_ne (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega) (fun e => by have := congrArg Fin.val e; (try dsimp at this); omega)
        have hswC_0 : swC ⟨0, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        have hswC_1 : swC ⟨1, by omega⟩ = ⟨1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
        refine ⟨B2, isCubic_relabel hB1 swR swC, noCut_relabel hB1nc swR swC, modeCond_relabel hB1mc swR swC,
          relabel B1 swR swC, ?_, ?_,
          by simp [B2, hswR_s0, hswC_0, hB1_s0], by simp [B2, hswR_s1, hswC_1, hB1_s1],
          by simp [B2, hswR_s0, swC, hbad.1, hbad.2], by simp only [B2, hswR_s0, hswR_s1, swC, Equiv.swap_apply_left, Equiv.swap_apply_right]; omega⟩
        · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
          dsimp [B2]; simp only [swR, Equiv.swap_apply_left]; rw [hB1_R1.2.2.2.2.2.2 (swC j)]
          by_cases h2 : j = ⟨2, by omega⟩
          · subst h2; simp [swC]
          · by_cases h3 : j = ⟨3, by omega⟩
            · subst h3; simp [swC]
            · simp [swC, Equiv.swap_apply_of_ne_of_ne h2 h3]
        · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
          dsimp [B2]; simp only [swR, Equiv.swap_apply_right]; rw [hB1_R0.2.2.2.2.2.2 (swC j)]
          by_cases h2 : j = ⟨2, by omega⟩
          · subst h2; simp [swC]
          · by_cases h3 : j = ⟨3, by omega⟩
            · subst h3; simp [swC]
            · simp [swC, Equiv.swap_apply_of_ne_of_ne h2 h3]
      · exact ⟨B1, hB1, hB1nc, hB1mc, rfl, hB1_R0, hB1_R1, hB1_s0, hB1_s1, hbad, hB1_ov⟩
    obtain ⟨B2, hB2, hB2nc, hB2mc, hB2p, hB2_R0, hB2_R1, hB2_s0, hB2_s1, hB2_no3, hB2_ov⟩ := hstep2
    -- Step 2c: Permute rows so 0↦0, 1↦1, 2↦s₀, 3↦s₁
    let fR2 : Fin 4 → Fin n := ![⟨0, by omega⟩, ⟨1, by omega⟩, s₀, s₁]
    have hfR2 : Function.Injective fR2 := by
      intro a b hab; fin_cases a <;> fin_cases b <;> simp [fR2] at hab ⊢ <;>
        first | (have := congrArg Fin.val hab; (try dsimp at this); omega) | exact absurd hab hs01 | exact absurd hab.symm hs01
    obtain ⟨ρ₂, hρ₂⟩ := exists_perm_of_inj 4 hn4 fR2 hfR2
    let M : Fin n → Fin n → ℕ := fun i j => B2 (ρ₂ i) j
    have hM : IsCubic M := isCubic_relabel hB2 ρ₂ (Equiv.refl _)
    have hMnc : NoCut M := noCut_relabel hB2nc ρ₂ (Equiv.refl _)
    have hMmc : ModeCond n 2 M := modeCond_relabel hB2mc ρ₂ (Equiv.refl _)
    have hρ2_0 : ρ₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by have := hρ₂ ⟨0, by decide⟩; exact this
    have hρ2_1 : ρ₂ ⟨1, by omega⟩ = ⟨1, by omega⟩ := by have := hρ₂ ⟨1, by decide⟩; exact this
    have hρ2_2 : ρ₂ ⟨2, by omega⟩ = s₀ := by have := hρ₂ ⟨2, by decide⟩; exact this
    have hρ2_3 : ρ₂ ⟨3, by omega⟩ = s₁ := by have := hρ₂ ⟨3, by decide⟩; exact this
    have hM_R0 : IsRowTriple M ⟨0, by omega⟩ (0, 1, 2) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => by dsimp [M]; rw [hρ2_0]; exact hB2_R0.2.2.2.2.2.2 j⟩
    have hM_R1 : IsRowTriple M ⟨1, by omega⟩ (0, 1, 3) :=
      ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => by dsimp [M]; rw [hρ2_1]; exact hB2_R1.2.2.2.2.2.2 j⟩
    have hMp : (∑ σ : Equiv.Perm (Fin n), ∏ i, M i (σ i)) = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
      exact (relabel B2 ρ₂ (Equiv.refl _)).trans (hB2p.trans (hB1p.trans (relabel A ρ₀ τ₀)))
    rw [← hMp]
    have hrem : n - (n - 2) = 2 := by omega
    exact dfs_sound n 2 hn3 hn10 (Or.inr (Or.inl rfl)) (n - 2) (le_refl _) (initC2 n) (hc2 hn4) M hM hMnc hMmc
      (by rw [hrem]; exact matches_initC2 hn4 hM hM_R0 hM_R1
              (by dsimp [M]; rw [hρ2_2]; exact hB2_s0) (by dsimp [M]; rw [hρ2_3]; exact hB2_s1)
              (by dsimp [M]; rw [hρ2_2]; exact hB2_no3) (by dsimp [M]; rw [hρ2_2, hρ2_3]; exact hB2_ov))
  · -- Case C1: every two distinct rows share ≤ 1 column!
    push Not at hov2
    have hlt2 : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → ∑ j : Fin n, A i₁ j * A i₂ j < 2 := hov2
    obtain ⟨r₀, r₁, r₂, hr01, hr02, hr12, hTeq⟩ := card_eq_three_iff (col_filter_card hA ⟨0, by omega⟩)
    have hr0m : r₀ ∈ univ.filter (fun i : Fin n => A i ⟨0, by omega⟩ = 1) := by rw [hTeq]; simp
    have hr1m : r₁ ∈ univ.filter (fun i : Fin n => A i ⟨0, by omega⟩ = 1) := by rw [hTeq]; simp
    have hr2m : r₂ ∈ univ.filter (fun i : Fin n => A i ⟨0, by omega⟩ = 1) := by rw [hTeq]; simp
    have hAr0 : A r₀ ⟨0, by omega⟩ = 1 := (mem_filter.mp hr0m).2
    have hAr1 : A r₁ ⟨0, by omega⟩ = 1 := (mem_filter.mp hr1m).2
    have hAr2 : A r₂ ⟨0, by omega⟩ = 1 := (mem_filter.mp hr2m).2
    obtain ⟨a₀, b₀, hab0, ha00, hb00, hsp0⟩ := exists_other_two_cols (A r₀) (hA.1 r₀) (hA.2.1 r₀) ⟨0, by omega⟩ hAr0
    obtain ⟨a₁, b₁, hab1, ha10, hb10, hsp1⟩ := exists_other_two_cols (A r₁) (hA.1 r₁) (hA.2.1 r₁) ⟨0, by omega⟩ hAr1
    obtain ⟨a₂, b₂, hab2, ha20, hb20, hsp2⟩ := exists_other_two_cols (A r₂) (hA.1 r₂) (hA.2.1 r₂) ⟨0, by omega⟩ hAr2
    have hdisj : ∀ (u v : Fin n) (c : Fin n), u ≠ v → A u ⟨0, by omega⟩ = 1 → A v ⟨0, by omega⟩ = 1 →
        c ≠ ⟨0, by omega⟩ → A u c = 1 → A v c = 1 → False := by
      intro u v c huv hu0 hv0 hc0 huc hvc
      have hlt := hlt2 u v huv
      have h2le : A u ⟨0, by omega⟩ * A v ⟨0, by omega⟩ + A u c * A v c ≤ ∑ j : Fin n, A u j * A v j := by
        rw [← sum_pair hc0.symm]
        exact sum_le_sum_of_subset (subset_univ _)
      rw [hu0, hv0, huc, hvc] at h2le
      omega
    have ha01 : a₀ ≠ a₁ := fun e => hdisj r₀ r₁ a₀ hr01 hAr0 hAr1 ha00 ((hsp0 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp1 _).mpr (Or.inr (Or.inl rfl)))
    have ha0b1 : a₀ ≠ b₁ := fun e => hdisj r₀ r₁ a₀ hr01 hAr0 hAr1 ha00 ((hsp0 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp1 _).mpr (Or.inr (Or.inr rfl)))
    have hb0a1 : b₀ ≠ a₁ := fun e => hdisj r₀ r₁ b₀ hr01 hAr0 hAr1 hb00 ((hsp0 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp1 _).mpr (Or.inr (Or.inl rfl)))
    have hb0b1 : b₀ ≠ b₁ := fun e => hdisj r₀ r₁ b₀ hr01 hAr0 hAr1 hb00 ((hsp0 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp1 _).mpr (Or.inr (Or.inr rfl)))
    have ha02 : a₀ ≠ a₂ := fun e => hdisj r₀ r₂ a₀ hr02 hAr0 hAr2 ha00 ((hsp0 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inl rfl)))
    have ha0b2 : a₀ ≠ b₂ := fun e => hdisj r₀ r₂ a₀ hr02 hAr0 hAr2 ha00 ((hsp0 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inr rfl)))
    have hb0a2 : b₀ ≠ a₂ := fun e => hdisj r₀ r₂ b₀ hr02 hAr0 hAr2 hb00 ((hsp0 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inl rfl)))
    have hb0b2 : b₀ ≠ b₂ := fun e => hdisj r₀ r₂ b₀ hr02 hAr0 hAr2 hb00 ((hsp0 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inr rfl)))
    have ha12 : a₁ ≠ a₂ := fun e => hdisj r₁ r₂ a₁ hr12 hAr1 hAr2 ha10 ((hsp1 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inl rfl)))
    have ha1b2 : a₁ ≠ b₂ := fun e => hdisj r₁ r₂ a₁ hr12 hAr1 hAr2 ha10 ((hsp1 _).mpr (Or.inr (Or.inl rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inr rfl)))
    have hb1a2 : b₁ ≠ a₂ := fun e => hdisj r₁ r₂ b₁ hr12 hAr1 hAr2 hb10 ((hsp1 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inl rfl)))
    have hb1b2 : b₁ ≠ b₂ := fun e => hdisj r₁ r₂ b₁ hr12 hAr1 hAr2 hb10 ((hsp1 _).mpr (Or.inr (Or.inr rfl))) (by rw [e]; exact (hsp2 _).mpr (Or.inr (Or.inr rfl)))
    have hab0' : a₀ ≠ b₀ := fun e => by rw [e] at hab0; exact lt_irrefl _ hab0
    have hab1' : a₁ ≠ b₁ := fun e => by rw [e] at hab1; exact lt_irrefl _ hab1
    have hab2' : a₂ ≠ b₂ := fun e => by rw [e] at hab2; exact lt_irrefl _ hab2
    let fC : Fin 7 → Fin n := ![⟨0, by omega⟩, a₀, b₀, a₁, b₁, a₂, b₂]
    have hfC : Function.Injective fC := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp [fC] at hxy ⊢ <;>
        first | exact absurd hxy ha00.symm | exact absurd hxy hb00.symm | exact absurd hxy ha10.symm |
                exact absurd hxy hb10.symm | exact absurd hxy ha20.symm | exact absurd hxy hb20.symm |
                exact absurd hxy ha00 | exact absurd hxy hb00 | exact absurd hxy ha10 |
                exact absurd hxy hb10 | exact absurd hxy ha20 | exact absurd hxy hb20 |
                exact absurd hxy hab0' | exact absurd hxy hab0'.symm | exact absurd hxy hab1' |
                exact absurd hxy hab1'.symm | exact absurd hxy hab2' | exact absurd hxy hab2'.symm |
                exact absurd hxy ha01 | exact absurd hxy ha01.symm | exact absurd hxy ha0b1 | exact absurd hxy ha0b1.symm |
                exact absurd hxy hb0a1 | exact absurd hxy hb0a1.symm | exact absurd hxy hb0b1 | exact absurd hxy hb0b1.symm |
                exact absurd hxy ha02 | exact absurd hxy ha02.symm | exact absurd hxy ha0b2 | exact absurd hxy ha0b2.symm |
                exact absurd hxy hb0a2 | exact absurd hxy hb0a2.symm | exact absurd hxy hb0b2 | exact absurd hxy hb0b2.symm |
                exact absurd hxy ha12 | exact absurd hxy ha12.symm | exact absurd hxy ha1b2 | exact absurd hxy ha1b2.symm |
                exact absurd hxy hb1a2 | exact absurd hxy hb1a2.symm | exact absurd hxy hb1b2 | exact absurd hxy hb1b2.symm
    have hn7 : 7 ≤ n := by
      have hcard := Fintype.card_le_of_injective fC hfC
      simpa using hcard
    let fR : Fin 3 → Fin n := ![r₀, r₁, r₂]
    have hfR : Function.Injective fR := by
      intro x y hxy; fin_cases x <;> fin_cases y <;> simp [fR] at hxy ⊢ <;>
        first | exact absurd hxy hr01 | exact absurd hxy hr02 | exact absurd hxy hr12 |
                exact absurd hxy hr01.symm | exact absurd hxy hr02.symm | exact absurd hxy hr12.symm
    obtain ⟨ρ, hρ⟩ := exists_perm_of_inj 3 (by omega) fR hfR
    obtain ⟨τ, hτ⟩ := exists_perm_of_inj 7 hn7 fC hfC
    let M : Fin n → Fin n → ℕ := fun i j => A (ρ i) (τ j)
    have hM : IsCubic M := isCubic_relabel hA ρ τ
    have hMnc : NoCut M := noCut_relabel hnc ρ τ
    have hMmc : ModeCond n 1 M := modeCond_relabel (by unfold ModeCond; simp; exact ⟨hlt2, hdistC⟩) ρ τ
    have hR0 : IsRowTriple M ⟨0, by omega⟩ (0, 1, 2) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
      dsimp [M]; rw [hρ ⟨0, by decide⟩, hsp0 (τ j), ← hτ ⟨0, by decide⟩, ← hτ ⟨1, by decide⟩, ← hτ ⟨2, by decide⟩]
      simp [τ.injective.eq_iff, Fin.ext_iff]
    have hR1 : IsRowTriple M ⟨1, by omega⟩ (0, 3, 4) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
      dsimp [M]; rw [hρ ⟨1, by decide⟩, hsp1 (τ j), ← hτ ⟨0, by decide⟩, ← hτ ⟨3, by decide⟩, ← hτ ⟨4, by decide⟩]
      simp [τ.injective.eq_iff, Fin.ext_iff]
    have hR2 : IsRowTriple M ⟨2, by omega⟩ (0, 5, 6) := by
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun j => ?_⟩
      dsimp [M]; rw [hρ ⟨2, by decide⟩, hsp2 (τ j), ← hτ ⟨0, by decide⟩, ← hτ ⟨5, by decide⟩, ← hτ ⟨6, by decide⟩]
      simp [τ.injective.eq_iff, Fin.ext_iff]
    rw [← relabel A ρ τ]
    have hrem : n - (n - 3) = 3 := by omega
    exact dfs_sound n 1 hn3 hn10 (Or.inl rfl) (n - 3) (by omega) (initC1 n) (hc1 hn7) M hM hMnc hMmc
      (by rw [hrem]; exact matches_initC1 hn7 hM hR0 hR1 hR2)

/-! ## Part 10: Kernel-verified DFS certificates for n = 3..10 -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private lemma check_3_to_8 :
    dfs 3 3 1 (initC3 3) = true ∧
    dfs 4 3 2 (initC3 4) = true ∧ dfs 4 2 2 (initC2 4) = true ∧
    dfs 5 3 3 (initC3 5) = true ∧ dfs 5 2 3 (initC2 5) = true ∧
    dfs 6 3 4 (initC3 6) = true ∧ dfs 6 2 4 (initC2 6) = true ∧
    dfs 7 3 5 (initC3 7) = true ∧ dfs 7 2 5 (initC2 7) = true ∧ dfs 7 1 4 (initC1 7) = true ∧
    dfs 8 3 6 (initC3 8) = true ∧ dfs 8 2 6 (initC2 8) = true ∧ dfs 8 1 5 (initC1 8) = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private lemma check_9_c3_c1 :
    dfs 9 3 7 (initC3 9) = true ∧ dfs 9 1 6 (initC1 9) = true := by
  decide +kernel

private def front9C2 : List State := expandOnce 9 2 6 (expandOnce 9 2 7 [initC2 9])

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private lemma check_9_c2_a : (front9C2.take 6).all (dfs 9 2 5) = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 6000 in
private lemma check_9_c2_b : (front9C2.drop 6).all (dfs 9 2 5) = true := by decide +kernel

private lemma check_9_c2 : dfs 9 2 7 (initC2 9) = true := by
  have h1 : ([initC2 9].all (dfs 9 2 7)) = true := by
    rw [dfs_expandOnce, dfs_expandOnce]
    exact all_take_drop (dfs 9 2 5) front9C2 6 check_9_c2_a check_9_c2_b
  simpa using h1

private def front10C3 : List State := expandOnce 10 3 7 (expandOnce 10 3 8 [initC3 10])

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c3_0 : (front10C3.take 5).all (dfs 10 3 6) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c3_1 : ((front10C3.drop 5).take 1).all (dfs 10 3 6) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c3_2 : (front10C3.drop 6).all (dfs 10 3 6) = true := by decide +kernel

private lemma check_10_c3 : dfs 10 3 8 (initC3 10) = true := by
  have h1 : ([initC3 10].all (dfs 10 3 8)) = true := by
    rw [dfs_expandOnce, dfs_expandOnce]
    exact all_take_drop (dfs 10 3 6) front10C3 5 check_10_c3_0
      (all_drop_split (dfs 10 3 6) front10C3 5 1 check_10_c3_1 check_10_c3_2)
  simpa using h1

private def front10C1 : List State := expandOnce 10 1 7 [initC1 10]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c1_0 : (front10C1.take 3).all (dfs 10 1 6) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c1_1 : (front10C1.drop 3).all (dfs 10 1 6) = true := by decide +kernel

private lemma check_10_c1 : dfs 10 1 7 (initC1 10) = true := by
  have h1 : ([initC1 10].all (dfs 10 1 7)) = true := by
    rw [dfs_expandOnce]
    exact all_take_drop (dfs 10 1 6) front10C1 3 check_10_c1_0 check_10_c1_1
  simpa using h1

private def front10C2 : List State :=
  expandOnce 10 2 6 (expandOnce 10 2 7 (expandOnce 10 2 8 [initC2 10]))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_0 : (front10C2.take 24).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_1 : ((front10C2.drop 24).take 11).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_2 : ((front10C2.drop 35).take 4).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_3 : ((front10C2.drop 39).take 5).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_4 : ((front10C2.drop 44).take 5).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_5 : ((front10C2.drop 49).take 4).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_6 : ((front10C2.drop 53).take 2).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_7 : ((front10C2.drop 55).take 3).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_8 : ((front10C2.drop 58).take 3).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_9 : ((front10C2.drop 61).take 1).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_10 : ((front10C2.drop 62).take 2).all (dfs 10 2 5) = true := by decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 6000 in
private lemma check_10_c2_11 : (front10C2.drop 64).all (dfs 10 2 5) = true := by decide +kernel

private lemma check_10_c2 : dfs 10 2 8 (initC2 10) = true := by
  have h1 : ([initC2 10].all (dfs 10 2 8)) = true := by
    rw [dfs_expandOnce, dfs_expandOnce, dfs_expandOnce]
    exact all_take_drop (dfs 10 2 5) front10C2 24 check_10_c2_0
      (all_drop_split (dfs 10 2 5) front10C2 24 11 check_10_c2_1
      (all_drop_split (dfs 10 2 5) front10C2 35 4 check_10_c2_2
      (all_drop_split (dfs 10 2 5) front10C2 39 5 check_10_c2_3
      (all_drop_split (dfs 10 2 5) front10C2 44 5 check_10_c2_4
      (all_drop_split (dfs 10 2 5) front10C2 49 4 check_10_c2_5
      (all_drop_split (dfs 10 2 5) front10C2 53 2 check_10_c2_6
      (all_drop_split (dfs 10 2 5) front10C2 55 3 check_10_c2_7
      (all_drop_split (dfs 10 2 5) front10C2 58 3 check_10_c2_8
      (all_drop_split (dfs 10 2 5) front10C2 61 1 check_10_c2_9
      (all_drop_split (dfs 10 2 5) front10C2 62 2 check_10_c2_10 check_10_c2_11))))))))))
  simpa using h1

/-! ## Part 11: Strong induction on n and final theorem -/

private lemma main_bound : ∀ n : ℕ, 3 ≤ n → n ≤ 10 →
    ∀ A : Fin n → Fin n → ℕ, IsCubic A →
      (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ∈ values n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn3 hn10 A hA
    by_cases hnc : NoCut A
    · obtain ⟨c33, c43, c42, c53, c52, c63, c62, c73, c72, c71, c83, c82, c81⟩ := check_3_to_8
      obtain ⟨c93, c91⟩ := check_9_c3_c1
      interval_cases n
      · exact connected_case_reduction (by decide) (by decide) c33 (fun h => by omega) (fun h => by omega) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c43 (fun _ => c42) (fun h => by omega) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c53 (fun _ => c52) (fun h => by omega) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c63 (fun _ => c62) (fun h => by omega) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c73 (fun _ => c72) (fun _ => c71) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c83 (fun _ => c82) (fun _ => c81) hA hnc
      · exact connected_case_reduction (by decide) (by decide) c93 (fun _ => check_9_c2) (fun _ => c91) hA hnc
      · exact connected_case_reduction (by decide) (by decide) check_10_c3 (fun _ => check_10_c2) (fun _ => check_10_c1) hA hnc
    · unfold NoCut at hnc
      push Not at hnc
      obtain ⟨s, t, h1, hlt, hcard, hcut⟩ := hnc
      exact split_reduction hn10 (fun m hmlt hm3 B hB => ih m hmlt hm3 (by omega) B hB) hA s t h1 hlt hcard hcut

end OMA.MincGreensteinH1

theorem OMA.solution : OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1.H1 := by
  intro n h3 h10 A hbit hrow hcol
  exact OMA.MincGreensteinH1.main_bound n h3 h10 A ⟨hbit, hrow, hcol⟩
