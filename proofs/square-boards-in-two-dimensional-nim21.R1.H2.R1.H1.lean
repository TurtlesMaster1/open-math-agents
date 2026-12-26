import OMAReductions.R_square_boards_in_two_dimensional_nim21_R1_H2_R1

-- Credit: @TurtlesMaster1

/-!
Proof of `square-boards-in-two-dimensional-nim21.R1.H2.R1.H1`: `grundy (Icc 1 5 ×ˢ Icc 1 5) = 0`.

Uses a verified winning-strategy DAG of 217 canonical 5×5 bitmask P-positions
(46 closed immediately by zero-diagonal transpose or row/column involution pairing,
and 171 verified inductively in 18 `decide +kernel` chunks via
`grundy_transpose`, `grundy_relabel`, `opening`, and `long_opening`).
-/

namespace OMA.Sol_nim21_5x5

open Finset OMA.S_square_boards_in_two_dimensional_nim21
  OMA.R_square_boards_in_two_dimensional_nim21_R1
  OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1

private def B5 : Finset (ℕ × ℕ) := Finset.Icc 1 5 ×ˢ Finset.Icc 1 5

private def bitIdx (p : ℕ × ℕ) : ℕ := 5 * (p.1 - 1) + (p.2 - 1)

private def boardOf (B : ℕ) : Finset (ℕ × ℕ) :=
  B5.filter fun p => B.testBit (bitIdx p)

private def buildBits (g : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => buildBits g k ||| (if g k then 2 ^ k else 0)

private lemma buildBits_testBit (g : ℕ → Bool) :
    ∀ n j, (buildBits g n).testBit j = (decide (j < n) && g j)
  | 0, j => by simp [buildBits, Nat.zero_testBit]
  | n + 1, j => by
    rw [buildBits, Nat.testBit_or, buildBits_testBit g n j]
    by_cases hjn : j < n
    · have hne : n ≠ j := by omega
      have hlt : j < n + 1 := by omega
      cases hgn : g n <;> simp [hjn, hlt, hne, Nat.testBit_two_pow, Nat.zero_testBit]
    · by_cases heq : j = n
      · subst heq
        have hlt : j < j + 1 := by omega
        cases hgj : g j <;> simp [hlt, Nat.testBit_two_pow, Nat.zero_testBit]
      · have hlt : ¬ j < n + 1 := by omega
        have hne : n ≠ j := by omega
        cases hgn : g n <;> simp [hjn, hlt, hne, Nat.testBit_two_pow, Nat.zero_testBit]

private lemma getD_mem {α : Type} : ∀ (l : List α) (d : α) (i : ℕ), i < l.length → l.getD i d ∈ l
  | [], _, _, h => by simp at h
  | a :: _, _, 0, _ => by simp [List.getD]
  | _ :: tl, d, i + 1, h => by
    simp only [List.getD]
    exact List.mem_cons_of_mem _ (getD_mem tl d i (by simpa using h))

private def pAt (p : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ → ℕ
  | 0 => p.1
  | 1 => p.2.1
  | 2 => p.2.2.1
  | 3 => p.2.2.2.1
  | _ => p.2.2.2.2

private def perms5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,2,3,4), (0,1,2,4,3), (0,1,3,2,4), (0,1,3,4,2), (0,1,4,2,3), (0,1,4,3,2), (0,2,1,3,4), (0,2,1,4,3), (0,2,3,1,4), (0,2,3,4,1), (0,2,4,1,3), (0,2,4,3,1), (0,3,1,2,4), (0,3,1,4,2), (0,3,2,1,4), (0,3,2,4,1), (0,3,4,1,2), (0,3,4,2,1), (0,4,1,2,3), (0,4,1,3,2), (0,4,2,1,3), (0,4,2,3,1), (0,4,3,1,2), (0,4,3,2,1), (1,0,2,3,4), (1,0,2,4,3), (1,0,3,2,4), (1,0,3,4,2), (1,0,4,2,3), (1,0,4,3,2), (1,2,0,3,4), (1,2,0,4,3), (1,2,3,0,4), (1,2,3,4,0), (1,2,4,0,3), (1,2,4,3,0), (1,3,0,2,4), (1,3,0,4,2), (1,3,2,0,4), (1,3,2,4,0), (1,3,4,0,2), (1,3,4,2,0), (1,4,0,2,3), (1,4,0,3,2), (1,4,2,0,3), (1,4,2,3,0), (1,4,3,0,2), (1,4,3,2,0), (2,0,1,3,4), (2,0,1,4,3), (2,0,3,1,4), (2,0,3,4,1), (2,0,4,1,3), (2,0,4,3,1), (2,1,0,3,4), (2,1,0,4,3), (2,1,3,0,4), (2,1,3,4,0), (2,1,4,0,3), (2,1,4,3,0), (2,3,0,1,4), (2,3,0,4,1), (2,3,1,0,4), (2,3,1,4,0), (2,3,4,0,1), (2,3,4,1,0), (2,4,0,1,3), (2,4,0,3,1), (2,4,1,0,3), (2,4,1,3,0), (2,4,3,0,1), (2,4,3,1,0), (3,0,1,2,4), (3,0,1,4,2), (3,0,2,1,4), (3,0,2,4,1), (3,0,4,1,2), (3,0,4,2,1), (3,1,0,2,4), (3,1,0,4,2), (3,1,2,0,4), (3,1,2,4,0), (3,1,4,0,2), (3,1,4,2,0), (3,2,0,1,4), (3,2,0,4,1), (3,2,1,0,4), (3,2,1,4,0), (3,2,4,0,1), (3,2,4,1,0), (3,4,0,1,2), (3,4,0,2,1), (3,4,1,0,2), (3,4,1,2,0), (3,4,2,0,1), (3,4,2,1,0), (4,0,1,2,3), (4,0,1,3,2), (4,0,2,1,3), (4,0,2,3,1), (4,0,3,1,2), (4,0,3,2,1), (4,1,0,2,3), (4,1,0,3,2), (4,1,2,0,3), (4,1,2,3,0), (4,1,3,0,2), (4,1,3,2,0), (4,2,0,1,3), (4,2,0,3,1), (4,2,1,0,3), (4,2,1,3,0), (4,2,3,0,1), (4,2,3,1,0), (4,3,0,1,2), (4,3,0,2,1), (4,3,1,0,2), (4,3,1,2,0), (4,3,2,0,1), (4,3,2,1,0)]

private def isPerm5 (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  (List.range 5).all (fun i =>
    decide (pAt p i < 5) &&
    (List.range 5).all (fun j => decide (i = j) || decide (pAt p i ≠ pAt p j))) &&
  (List.range 5).all (fun y => (List.range 5).any fun x => pAt p x == y)

set_option maxRecDepth 20000 in
private lemma perms5_valid : perms5.all isPerm5 = true := by decide +kernel
private lemma perms5_len : perms5.length = 120 := by decide +kernel

private lemma perm_valid {i : ℕ} (hi : i < 120) :
    isPerm5 (perms5.getD i (0, 1, 2, 3, 4)) = true :=
  List.all_eq_true.mp perms5_valid _ (getD_mem perms5 (0, 1, 2, 3, 4) i (by rw [perms5_len]; exact hi))

private lemma isPerm5_lt {p} (hp : isPerm5 p = true) {i : ℕ} (hi : i < 5) : pAt p i < 5 := by
  unfold isPerm5 at hp
  rw [Bool.and_eq_true] at hp
  have h1 := List.all_eq_true.mp hp.1 i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true, decide_eq_true_eq] at h1
  exact h1.1

private lemma isPerm5_inj {p} (hp : isPerm5 p = true) {i j : ℕ} (hi : i < 5) (hj : j < 5)
    (heq : pAt p i = pAt p j) : i = j := by
  unfold isPerm5 at hp
  rw [Bool.and_eq_true] at hp
  have h1 := List.all_eq_true.mp hp.1 i (List.mem_range.mpr hi)
  rw [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.2 j (List.mem_range.mpr hj)
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h2
  rcases h2 with h | h
  · exact h
  · exact absurd heq h

private lemma isPerm5_surj {p} (hp : isPerm5 p = true) {y : ℕ} (hy : y < 5) :
    ∃ x < 5, pAt p x = y := by
  unfold isPerm5 at hp
  rw [Bool.and_eq_true] at hp
  have h1 := List.all_eq_true.mp hp.2 y (List.mem_range.mpr hy)
  obtain ⟨x, hx, hxy⟩ := List.any_eq_true.mp h1
  exact ⟨x, List.mem_range.mp hx, beq_iff_eq.mp hxy⟩

private def extPerm (p : ℕ × ℕ × ℕ × ℕ × ℕ) (x : ℕ) : ℕ :=
  if 1 ≤ x ∧ x ≤ 5 then pAt p (x - 1) + 1 else x

private lemma extPerm_inj {p} (hp : isPerm5 p = true) : Function.Injective (extPerm p) := by
  intro x y hxy
  unfold extPerm at hxy
  split_ifs at hxy with hx hy hy
  · have h := isPerm5_inj hp (by omega) (by omega) (by omega)
    omega
  · have hlt := isPerm5_lt hp (show x - 1 < 5 by omega)
    omega
  · have hlt := isPerm5_lt hp (show y - 1 < 5 by omega)
    omega
  · exact hxy

private def relabel (invR invC : ℕ × ℕ × ℕ × ℕ × ℕ) (B : ℕ) : ℕ :=
  buildBits (fun k => B.testBit (5 * pAt invR (k / 5) + pAt invC (k % 5))) 25

private def transBits (B : ℕ) : ℕ :=
  buildBits (fun k => B.testBit (5 * (k % 5) + (k / 5))) 25

private def applySymm (tr : Bool) (ir ic : ℕ) (B : ℕ) : ℕ :=
  relabel (perms5.getD ir (0, 1, 2, 3, 4)) (perms5.getD ic (0, 1, 2, 3, 4))
    (if tr then transBits B else B)

private lemma boardOf_relabel {invR invC} (hR : isPerm5 invR = true) (hC : isPerm5 invC = true)
    (B : ℕ) :
    (boardOf (relabel invR invC B)).image (Prod.map (extPerm invR) (extPerm invC)) = boardOf B := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc,
    Prod.map_apply, Prod.mk.injEq, bitIdx]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx1, hx5⟩, ⟨hy1, hy5⟩⟩, hbit⟩, ha, hb⟩
    rw [relabel, buildBits_testBit] at hbit
    have hlt : 5 * (x - 1) + (y - 1) < 25 := by omega
    have hdiv : (5 * (x - 1) + (y - 1)) / 5 = x - 1 := by omega
    have hmod : (5 * (x - 1) + (y - 1)) % 5 = y - 1 := by omega
    rw [decide_eq_true hlt, Bool.true_and, hdiv, hmod] at hbit
    have ha' : a = pAt invR (x - 1) + 1 := by
      rw [← ha, extPerm, if_pos ⟨hx1, hx5⟩]
    have hb' : b = pAt invC (y - 1) + 1 := by
      rw [← hb, extPerm, if_pos ⟨hy1, hy5⟩]
    have hRlt := isPerm5_lt hR (show x - 1 < 5 by omega)
    have hClt := isPerm5_lt hC (show y - 1 < 5 by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    rwa [show a - 1 = pAt invR (x - 1) by omega, show b - 1 = pAt invC (y - 1) by omega]
  · rintro ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, hbit⟩
    obtain ⟨r, hr, hreq⟩ := isPerm5_surj hR (show a - 1 < 5 by omega)
    obtain ⟨c, hc, hceq⟩ := isPerm5_surj hC (show b - 1 < 5 by omega)
    refine ⟨(r + 1, c + 1), ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩, ?_, ?_⟩
    · rw [relabel, buildBits_testBit]
      have hlt : 5 * (r + 1 - 1) + (c + 1 - 1) < 25 := by omega
      have hdiv : (5 * (r + 1 - 1) + (c + 1 - 1)) / 5 = r := by omega
      have hmod : (5 * (r + 1 - 1) + (c + 1 - 1)) % 5 = c := by omega
      rw [decide_eq_true hlt, Bool.true_and, hdiv, hmod, hreq, hceq]
      exact hbit
    · rw [extPerm, if_pos ⟨by omega, by omega⟩]
      simp only [Nat.add_sub_cancel, hreq]
      omega
    · rw [extPerm, if_pos ⟨by omega, by omega⟩]
      simp only [Nat.add_sub_cancel, hceq]
      omega

private lemma boardOf_transBits (B : ℕ) :
    boardOf (transBits B) = (boardOf B).image Prod.swap := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc,
    Prod.swap_prod_mk, Prod.mk.injEq, bitIdx]
  constructor
  · rintro ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, hbit⟩
    rw [transBits, buildBits_testBit] at hbit
    have hlt : 5 * (a - 1) + (b - 1) < 25 := by omega
    have hdiv : (5 * (a - 1) + (b - 1)) / 5 = a - 1 := by omega
    have hmod : (5 * (a - 1) + (b - 1)) % 5 = b - 1 := by omega
    rw [decide_eq_true hlt, Bool.true_and, hdiv, hmod] at hbit
    exact ⟨(b, a), ⟨⟨⟨hb1, hb5⟩, ⟨ha1, ha5⟩⟩, hbit⟩, rfl, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨⟨⟨hx1, hx5⟩, ⟨hy1, hy5⟩⟩, hbit⟩, rfl, rfl⟩
    refine ⟨⟨⟨hy1, hy5⟩, ⟨hx1, hx5⟩⟩, ?_⟩
    rw [transBits, buildBits_testBit]
    have hlt : 5 * (y - 1) + (x - 1) < 25 := by omega
    have hdiv : (5 * (y - 1) + (x - 1)) / 5 = y - 1 := by omega
    have hmod : (5 * (y - 1) + (x - 1)) % 5 = x - 1 := by omega
    rw [decide_eq_true hlt, Bool.true_and, hdiv, hmod]
    exact hbit

private lemma grundy_applySymm (tr : Bool) {ir ic : ℕ} (hir : ir < 120) (hic : ic < 120) (B : ℕ) :
    grundy (boardOf (applySymm tr ir ic B)) = grundy (boardOf B) := by
  unfold applySymm
  have hR := perm_valid hir
  have hC := perm_valid hic
  have hrel := grundy_relabel _ _ (extPerm_inj hR) (extPerm_inj hC)
    (boardOf (relabel (perms5.getD ir (0, 1, 2, 3, 4)) (perms5.getD ic (0, 1, 2, 3, 4))
      (if tr then transBits B else B)))
  rw [boardOf_relabel hR hC] at hrel
  rw [← hrel]
  cases tr
  · rfl
  · simp only [ite_true, boardOf_transBits, grundy_transpose]

-- Instant-symmetry pairing lemmas
private theorem grundy_eq_zero_of_inv (S0 : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℕ × ℕ)
    (hinv : ∀ p, F (F p) = p)
    (hlegal : ∀ S T, S ⊆ S0 → (∀ p ∈ S, F p ∈ S) → IsLegalRemoval S T →
      IsLegalRemoval (S \ T) (T.image F)) :
    ∀ k : ℕ, ∀ S : Finset (ℕ × ℕ), S.card = k → S ⊆ S0 → (∀ p ∈ S, F p ∈ S) → grundy S = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hk hsub hS
    rw [grundy_unfold S]
    apply mex_eq_zero_of_notMem
    rintro ⟨T, hT, h0⟩
    have hTF := hlegal S T hsub hS hT
    have hS' : ∀ p ∈ (S \ T) \ T.image F, F p ∈ (S \ T) \ T.image F := by
      intro p hp
      simp only [Finset.mem_sdiff, Finset.mem_image] at hp ⊢
      refine ⟨⟨hS p hp.1.1, ?_⟩, ?_⟩
      · intro hFpT
        exact hp.2 ⟨F p, hFpT, hinv p⟩
      · rintro ⟨q, hqT, hFq⟩
        have hqp : q = p := by
          have e := congrArg F hFq
          rw [hinv, hinv] at e
          exact e
        subst hqp
        exact hp.1.2 hqT
    have hsub' : (S \ T) \ T.image F ⊆ S0 :=
      Finset.sdiff_subset.trans (Finset.sdiff_subset.trans hsub)
    have hlt : ((S \ T) \ T.image F).card < k := by
      rw [← hk]
      exact lt_of_le_of_lt (Finset.card_le_card Finset.sdiff_subset)
        (Finset.card_lt_card (Finset.sdiff_ssubset hT.2.1 hT.1))
    have h0' : grundy ((S \ T) \ T.image F) = 0 := ih _ hlt _ rfl hsub' hS'
    exact grundy_ne_zero_of_move (S \ T) (T.image F) hTF h0' h0

private def checkTransInv (ip ipInv B : ℕ) : Bool :=
  let pi := perms5.getD ip (0, 1, 2, 3, 4)
  let piInv := perms5.getD ipInv (0, 1, 2, 3, 4)
  decide (ip < 120) && decide (ipInv < 120) &&
  (List.range 5).all (fun i => pAt pi (pAt piInv i) == i && pAt piInv (pAt pi i) == i) &&
  (List.range 5).all (fun r => !B.testBit (5 * r + pAt pi r)) &&
  (List.range 5).all (fun r => (List.range 5).all fun c =>
    B.testBit (5 * r + c) == B.testBit (5 * pAt piInv c + pAt pi r))

private theorem grundy_of_checkTransInv {ip ipInv B : ℕ} (h : checkTransInv ip ipInv B = true) :
    grundy (boardOf B) = 0 := by
  unfold checkTransInv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hip, hipInv⟩, hbi⟩, hdiag⟩, hsym⟩ := h
  set pi := perms5.getD ip (0, 1, 2, 3, 4)
  set piInv := perms5.getD ipInv (0, 1, 2, 3, 4)
  have hpi := perm_valid hip
  have hpiInv := perm_valid hipInv
  have hlr : ∀ i < 5, pAt pi (pAt piInv i) = i ∧ pAt piInv (pAt pi i) = i := by
    intro i hi
    have hh := List.all_eq_true.mp hbi i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact hh
  have hdg : ∀ r < 5, B.testBit (5 * r + pAt pi r) = false := by
    intro r hr
    have hh := List.all_eq_true.mp hdiag r (List.mem_range.mpr hr)
    simpa using hh
  have hsy : ∀ r < 5, ∀ c < 5, B.testBit (5 * r + c) = B.testBit (5 * pAt piInv c + pAt pi r) := by
    intro r hr c hc
    have h1 := List.all_eq_true.mp hsym r (List.mem_range.mpr hr)
    exact beq_iff_eq.mp (List.all_eq_true.mp h1 c (List.mem_range.mpr hc))
  let F : ℕ × ℕ → ℕ × ℕ := fun p =>
    if 1 ≤ p.1 ∧ p.1 ≤ 5 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5 then
      (pAt piInv (p.2 - 1) + 1, pAt pi (p.1 - 1) + 1)
    else p
  have hF_inv : ∀ p, F (F p) = p := by
    intro ⟨a, b⟩
    dsimp only [F]
    split_ifs with h1 h2
    · have ha : a - 1 < 5 := by omega
      have hb : b - 1 < 5 := by omega
      simp only [Nat.add_sub_cancel, (hlr _ ha).2, (hlr _ hb).1]
      exact Prod.ext (by omega) (by omega)
    · exfalso
      have hlt1 := isPerm5_lt hpiInv (show b - 1 < 5 by omega)
      have hlt2 := isPerm5_lt hpi (show a - 1 < 5 by omega)
      omega
    · rw [if_neg h1]
  have hF_mem : ∀ p ∈ boardOf B, F p ∈ boardOf B := by
    intro ⟨a, b⟩ hp
    simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx] at hp ⊢
    obtain ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, hbit⟩ := hp
    dsimp only [F]
    rw [if_pos ⟨ha1, ha5, hb1, hb5⟩]
    have hlt1 := isPerm5_lt hpiInv (show b - 1 < 5 by omega)
    have hlt2 := isPerm5_lt hpi (show a - 1 < 5 by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    simp only [Nat.add_sub_cancel]
    rw [← hsy (a - 1) (by omega) (b - 1) (by omega)]
    exact hbit
  apply grundy_eq_zero_of_inv (boardOf B) F hF_inv _ (boardOf B).card (boardOf B) rfl Subset.rfl hF_mem
  intro S T hsub hS ⟨hne, hTS, hline⟩
  refine ⟨hne.image F, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_sdiff]
    refine ⟨hS p (hTS hpT), ?_⟩
    intro hFpT
    have hpB := hsub (hTS hpT)
    simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx] at hpB
    obtain ⟨⟨⟨hp1, hp5⟩, ⟨hq1, hq5⟩⟩, hbit⟩ := hpB
    have hFp_eq : F p = (pAt piInv (p.2 - 1) + 1, pAt pi (p.1 - 1) + 1) := by
      dsimp only [F]; rw [if_pos ⟨hp1, hp5, hq1, hq5⟩]
    rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
    · have e1 : p.1 = i := hi p hpT
      have e2 : (F p).1 = i := hi (F p) hFpT
      rw [hFp_eq] at e2
      have hpc : p.2 - 1 = pAt pi (p.1 - 1) := by
        have h1 : pAt piInv (p.2 - 1) = p.1 - 1 := by omega
        have h2 := congrArg (pAt pi) h1
        rw [(hlr (p.2 - 1) (by omega)).1] at h2
        exact h2
      rw [hpc, hdg (p.1 - 1) (by omega)] at hbit
      exact Bool.false_ne_true hbit
    · have e1 : p.2 = j := hj p hpT
      have e2 : (F p).2 = j := hj (F p) hFpT
      rw [hFp_eq] at e2
      have hpc : p.2 - 1 = pAt pi (p.1 - 1) := by omega
      rw [hpc, hdg (p.1 - 1) (by omega)] at hbit
      exact Bool.false_ne_true hbit
  · obtain ⟨p0, hp0⟩ := hne
    have hp0B := hsub (hTS hp0)
    simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hp0B
    rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
    · right
      refine ⟨pAt pi (i - 1) + 1, ?_⟩
      intro q hq
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
      have hpB := hsub (hTS hpT)
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hpB
      dsimp only [F]
      rw [if_pos ⟨hpB.1.1.1, hpB.1.1.2, hpB.1.2.1, hpB.1.2.2⟩, hi p hpT]
    · left
      refine ⟨pAt piInv (j - 1) + 1, ?_⟩
      intro q hq
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
      have hpB := hsub (hTS hpT)
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hpB
      dsimp only [F]
      rw [if_pos ⟨hpB.1.1.1, hpB.1.1.2, hpB.1.2.1, hpB.1.2.2⟩, hj p hpT]

private def checkEvenInv (ir ic B : ℕ) : Bool :=
  let fr := perms5.getD ir (0, 1, 2, 3, 4)
  let fc := perms5.getD ic (0, 1, 2, 3, 4)
  decide (ir < 120) && decide (ic < 120) &&
  (List.range 5).all (fun i => pAt fr (pAt fr i) == i && pAt fc (pAt fc i) == i) &&
  (List.range 5).all (fun r => (List.range 5).all fun c =>
    !B.testBit (5 * r + c) ||
    (decide (pAt fr r ≠ r) && decide (pAt fc c ≠ c) && B.testBit (5 * pAt fr r + pAt fc c)))

private theorem grundy_of_checkEvenInv {ir ic B : ℕ} (h : checkEvenInv ir ic B = true) :
    grundy (boardOf B) = 0 := by
  unfold checkEvenInv at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hir, hic⟩, hinv⟩, hsym⟩ := h
  set fr := perms5.getD ir (0, 1, 2, 3, 4)
  set fc := perms5.getD ic (0, 1, 2, 3, 4)
  have hfr := perm_valid hir
  have hfc := perm_valid hic
  have hff : ∀ i < 5, pAt fr (pAt fr i) = i ∧ pAt fc (pAt fc i) = i := by
    intro i hi
    have hh := List.all_eq_true.mp hinv i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    exact hh
  have hsy : ∀ r < 5, ∀ c < 5, B.testBit (5 * r + c) = true →
      pAt fr r ≠ r ∧ pAt fc c ≠ c ∧ B.testBit (5 * pAt fr r + pAt fc c) = true := by
    intro r hr c hc hbit
    have h1 := List.all_eq_true.mp hsym r (List.mem_range.mpr hr)
    have h2 := List.all_eq_true.mp h1 c (List.mem_range.mpr hc)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, decide_eq_true_eq] at h2
    rcases h2 with hf | ⟨⟨h1', h2'⟩, h3'⟩
    · rw [hbit] at hf; exact absurd hf (by decide)
    · exact ⟨h1', h2', h3'⟩
  let F : ℕ × ℕ → ℕ × ℕ := fun p =>
    if 1 ≤ p.1 ∧ p.1 ≤ 5 ∧ 1 ≤ p.2 ∧ p.2 ≤ 5 then
      (pAt fr (p.1 - 1) + 1, pAt fc (p.2 - 1) + 1)
    else p
  have hF_inv : ∀ p, F (F p) = p := by
    intro ⟨a, b⟩
    dsimp only [F]
    split_ifs with h1 h2
    · have ha : a - 1 < 5 := by omega
      have hb : b - 1 < 5 := by omega
      simp only [Nat.add_sub_cancel, (hff _ ha).1, (hff _ hb).2]
      exact Prod.ext (by omega) (by omega)
    · exfalso
      have hlt1 := isPerm5_lt hfr (show a - 1 < 5 by omega)
      have hlt2 := isPerm5_lt hfc (show b - 1 < 5 by omega)
      omega
    · rw [if_neg h1]
  have hF_mem : ∀ p ∈ boardOf B, F p ∈ boardOf B := by
    intro ⟨a, b⟩ hp
    simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx] at hp ⊢
    obtain ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, hbit⟩ := hp
    dsimp only [F]
    rw [if_pos ⟨ha1, ha5, hb1, hb5⟩]
    have hlt1 := isPerm5_lt hfr (show a - 1 < 5 by omega)
    have hlt2 := isPerm5_lt hfc (show b - 1 < 5 by omega)
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
    simp only [Nat.add_sub_cancel]
    exact (hsy (a - 1) (by omega) (b - 1) (by omega) hbit).2.2
  apply grundy_eq_zero_of_inv (boardOf B) F hF_inv _ (boardOf B).card (boardOf B) rfl Subset.rfl hF_mem
  intro S T hsub hS ⟨hne, hTS, hline⟩
  refine ⟨hne.image F, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_sdiff]
    refine ⟨hS p (hTS hpT), ?_⟩
    intro hFpT
    have hpB := hsub (hTS hpT)
    simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx] at hpB
    obtain ⟨⟨⟨hp1, hp5⟩, ⟨hq1, hq5⟩⟩, hbit⟩ := hpB
    have hFp_eq : F p = (pAt fr (p.1 - 1) + 1, pAt fc (p.2 - 1) + 1) := by
      dsimp only [F]; rw [if_pos ⟨hp1, hp5, hq1, hq5⟩]
    have hne_rc := hsy (p.1 - 1) (by omega) (p.2 - 1) (by omega) hbit
    rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
    · have e1 : p.1 = i := hi p hpT
      have e2 : (F p).1 = i := hi (F p) hFpT
      rw [hFp_eq] at e2
      exact hne_rc.1 (by omega)
    · have e1 : p.2 = j := hj p hpT
      have e2 : (F p).2 = j := hj (F p) hFpT
      rw [hFp_eq] at e2
      exact hne_rc.2.1 (by omega)
  · rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
    · left
      refine ⟨pAt fr (i - 1) + 1, ?_⟩
      intro q hq
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
      have hpB := hsub (hTS hpT)
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hpB
      dsimp only [F]
      rw [if_pos ⟨hpB.1.1.1, hpB.1.1.2, hpB.1.2.1, hpB.1.2.2⟩, hi p hpT]
    · right
      refine ⟨pAt fc (j - 1) + 1, ?_⟩
      intro q hq
      obtain ⟨p, hpT, rfl⟩ := Finset.mem_image.mp hq
      have hpB := hsub (hTS hpT)
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hpB
      dsimp only [F]
      rw [if_pos ⟨hpB.1.1.1, hpB.1.1.2, hpB.1.2.1, hpB.1.2.2⟩, hj p hpT]

-- Move mask encoding & legality
private def moveMask (isCol : Bool) (line sub : ℕ) : ℕ :=
  buildBits (fun k =>
    if isCol then decide (k % 5 = line) && sub.testBit (k / 5)
    else decide (k / 5 = line) && sub.testBit (k % 5)) 25

private lemma bit_sub_of_and_eq {M B : ℕ} (h : (M &&& B) = M) (k : ℕ)
    (hk : M.testBit k = true) : B.testBit k = true := by
  have e := congrArg (fun x => x.testBit k) h
  rw [Nat.testBit_and, hk, Bool.true_and] at e
  exact e

private lemma and_eq_of_bit_sub {M B : ℕ} (h : ∀ k, M.testBit k = true → B.testBit k = true) :
    (M &&& B) = M := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hm : M.testBit k
  · simp
  · simp [h k hm]

private lemma boardOf_xor_eq_sdiff {B M : ℕ} (h : (M &&& B) = M) :
    boardOf (B ^^^ M) = boardOf B \ boardOf M := by
  ext p
  simp only [boardOf, Finset.mem_filter, Finset.mem_sdiff, Nat.testBit_xor]
  constructor
  · rintro ⟨hp, hxor⟩
    cases hB : B.testBit (bitIdx p) <;> cases hM : M.testBit (bitIdx p)
    · simp [hB, hM] at hxor
    · have := bit_sub_of_and_eq h (bitIdx p) hM; rw [hB] at this; exact absurd this (by decide)
    · exact ⟨⟨hp, hB⟩, fun hc => by rw [hM] at hc; exact Bool.false_ne_true hc.2⟩
    · simp [hB, hM] at hxor
  · rintro ⟨⟨hp, hB⟩, hnot⟩
    have hM : M.testBit (bitIdx p) = false := by
      cases hm : M.testBit (bitIdx p)
      · rfl
      · exact absurd ⟨hp, hm⟩ hnot
    exact ⟨hp, by simp [hB, hM]⟩

private lemma sub_has_bit : ∀ sub : ℕ, 1 ≤ sub → sub < 32 → ∃ j < 5, sub.testBit j = true := by
  decide

private lemma moveMask_legal {isCol : Bool} {line sub B : ℕ} (hl : line < 5)
    (hs1 : 1 ≤ sub) (hs2 : sub < 32) (hsub : (moveMask isCol line sub &&& B) = moveMask isCol line sub) :
    IsLegalRemoval (boardOf B) (boardOf (moveMask isCol line sub)) := by
  obtain ⟨j, hj, hjb⟩ := sub_has_bit sub hs1 hs2
  refine ⟨?_, ?_, ?_⟩
  · cases isCol
    · refine ⟨(line + 1, j + 1), ?_⟩
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        Nat.add_sub_cancel, moveMask, buildBits_testBit]
      have hlt : 5 * line + j < 25 := by omega
      have hdiv : (5 * line + j) / 5 = line := by omega
      have hmod : (5 * line + j) % 5 = j := by omega
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp [hlt, hdiv, hmod, hjb]⟩
    · refine ⟨(j + 1, line + 1), ?_⟩
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        Nat.add_sub_cancel, moveMask, buildBits_testBit]
      have hlt : 5 * j + line < 25 := by omega
      have hdiv : (5 * j + line) / 5 = j := by omega
      have hmod : (5 * j + line) % 5 = line := by omega
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp [hlt, hdiv, hmod, hjb]⟩
  · intro p hp
    simp only [boardOf, Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, bit_sub_of_and_eq hsub (bitIdx p) hp.2⟩
  · cases isCol
    · left
      refine ⟨line + 1, ?_⟩
      intro p hp
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hdiv : (5 * (p.1 - 1) + (p.2 - 1)) / 5 = p.1 - 1 := by omega
      omega
    · right
      refine ⟨line + 1, ?_⟩
      intro p hp
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq] at hp
      have hmod : (5 * (p.1 - 1) + (p.2 - 1)) % 5 = p.2 - 1 := by omega
      omega

private def pack5 (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  b0.toNat + 2 * b1.toNat + 4 * b2.toNat + 8 * b3.toNat + 16 * b4.toNat

private lemma pack5_lt : ∀ b0 b1 b2 b3 b4 : Bool, pack5 b0 b1 b2 b3 b4 < 32 := by decide
private lemma pack5_bit : ∀ b0 b1 b2 b3 b4 : Bool,
    (pack5 b0 b1 b2 b3 b4).testBit 0 = b0 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 1 = b1 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 2 = b2 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 3 = b3 ∧
    (pack5 b0 b1 b2 b3 b4).testBit 4 = b4 := by decide

private lemma exists_moveMask {B : ℕ} {T : Finset (ℕ × ℕ)} (hT : IsLegalRemoval (boardOf B) T) :
    ∃ isCol : Bool, ∃ line < 5, ∃ sub, 1 ≤ sub ∧ sub < 32 ∧
      (moveMask isCol line sub &&& B) = moveMask isCol line sub ∧
      T = boardOf (moveMask isCol line sub) := by
  obtain ⟨hne, hTS, hline⟩ := hT
  obtain ⟨p0, hp0⟩ := hne
  have hp0B := hTS hp0
  simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hp0B
  rcases hline with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hi1 : 1 ≤ i ∧ i ≤ 5 := by rw [← hi p0 hp0]; exact hp0B.1.1
    let sub := pack5 (decide ((i, 1) ∈ T)) (decide ((i, 2) ∈ T)) (decide ((i, 3) ∈ T))
      (decide ((i, 4) ∈ T)) (decide ((i, 5) ∈ T))
    have hbit : ∀ c < 5, sub.testBit c = decide ((i, c + 1) ∈ T) := by
      intro c hc
      have pb := pack5_bit (decide ((i, 1) ∈ T)) (decide ((i, 2) ∈ T)) (decide ((i, 3) ∈ T))
        (decide ((i, 4) ∈ T)) (decide ((i, 5) ∈ T))
      interval_cases c
      · exact pb.1
      · exact pb.2.1
      · exact pb.2.2.1
      · exact pb.2.2.2.1
      · exact pb.2.2.2.2
    have hsub_pos : 1 ≤ sub := by
      by_contra h0
      have hze : sub = 0 := by omega
      have hb := hbit (p0.2 - 1) (by omega)
      rw [hze, Nat.zero_testBit] at hb
      have hp0eq : (i, p0.2 - 1 + 1) = p0 := Prod.ext (hi p0 hp0).symm (by omega)
      rw [hp0eq, decide_eq_true hp0] at hb
      exact Bool.false_ne_true hb
    have hTeq : T = boardOf (moveMask false (i - 1) sub) := by
      ext ⟨a, b⟩
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro hmem
        have hB := hTS hmem
        simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hB
        have hai : a = i := hi (a, b) hmem
        have hlt : 5 * (a - 1) + (b - 1) < 25 := by omega
        have hdiv : (5 * (a - 1) + (b - 1)) / 5 = a - 1 := by omega
        have hmod : (5 * (a - 1) + (b - 1)) % 5 = b - 1 := by omega
        refine ⟨hB.1, hlt, by omega, ?_⟩
        rw [hmod, hbit (b - 1) (by omega), decide_eq_true_eq]
        rwa [show (i, b - 1 + 1) = (a, b) by exact Prod.ext hai.symm (by omega)]
      · rintro ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, _, hdiv, htb⟩
        have hdiv' : (5 * (a - 1) + (b - 1)) / 5 = a - 1 := by omega
        have hmod' : (5 * (a - 1) + (b - 1)) % 5 = b - 1 := by omega
        rw [hmod', hbit (b - 1) (by omega), decide_eq_true_eq] at htb
        rwa [show (a, b) = (i, b - 1 + 1) by exact Prod.ext (by omega) (by omega)]
    have hand : (moveMask false (i - 1) sub &&& B) = moveMask false (i - 1) sub := by
      apply and_eq_of_bit_sub
      intro k hk
      rw [moveMask, buildBits_testBit] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hk25, hdiv, hsb⟩ := hk
      have hmem : (k / 5 + 1, k % 5 + 1) ∈ boardOf (moveMask false (i - 1) sub) := by
        simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
          Nat.add_sub_cancel, moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq]
        have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
        rw [hk_eq]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hk25, hdiv, hsb⟩
      rw [← hTeq] at hmem
      have hB := hTS hmem
      simp only [boardOf, Finset.mem_filter, bitIdx, Nat.add_sub_cancel] at hB
      have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
      rwa [hk_eq] at hB
    exact ⟨false, i - 1, by omega, sub, hsub_pos, pack5_lt _ _ _ _ _, hand, hTeq⟩
  · have hj1 : 1 ≤ j ∧ j ≤ 5 := by rw [← hj p0 hp0]; exact hp0B.1.2
    let sub := pack5 (decide ((1, j) ∈ T)) (decide ((2, j) ∈ T)) (decide ((3, j) ∈ T))
      (decide ((4, j) ∈ T)) (decide ((5, j) ∈ T))
    have hbit : ∀ r < 5, sub.testBit r = decide ((r + 1, j) ∈ T) := by
      intro r hr
      have pb := pack5_bit (decide ((1, j) ∈ T)) (decide ((2, j) ∈ T)) (decide ((3, j) ∈ T))
        (decide ((4, j) ∈ T)) (decide ((5, j) ∈ T))
      interval_cases r
      · exact pb.1
      · exact pb.2.1
      · exact pb.2.2.1
      · exact pb.2.2.2.1
      · exact pb.2.2.2.2
    have hsub_pos : 1 ≤ sub := by
      by_contra h0
      have hze : sub = 0 := by omega
      have hb := hbit (p0.1 - 1) (by omega)
      rw [hze, Nat.zero_testBit] at hb
      have hp0eq : (p0.1 - 1 + 1, j) = p0 := Prod.ext (by omega) (hj p0 hp0).symm
      rw [hp0eq, decide_eq_true hp0] at hb
      exact Bool.false_ne_true hb
    have hTeq : T = boardOf (moveMask true (j - 1) sub) := by
      ext ⟨a, b⟩
      simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
        moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · intro hmem
        have hB := hTS hmem
        simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc] at hB
        have hbj : b = j := hj (a, b) hmem
        have hlt : 5 * (a - 1) + (b - 1) < 25 := by omega
        have hdiv : (5 * (a - 1) + (b - 1)) / 5 = a - 1 := by omega
        have hmod : (5 * (a - 1) + (b - 1)) % 5 = b - 1 := by omega
        refine ⟨hB.1, hlt, by omega, ?_⟩
        rw [hdiv, hbit (a - 1) (by omega), decide_eq_true_eq]
        rwa [show (a - 1 + 1, j) = (a, b) by exact Prod.ext (by omega) hbj.symm]
      · rintro ⟨⟨⟨ha1, ha5⟩, ⟨hb1, hb5⟩⟩, _, hmod, htb⟩
        have hdiv' : (5 * (a - 1) + (b - 1)) / 5 = a - 1 := by omega
        have hmod' : (5 * (a - 1) + (b - 1)) % 5 = b - 1 := by omega
        rw [hdiv', hbit (a - 1) (by omega), decide_eq_true_eq] at htb
        rwa [show (a, b) = (a - 1 + 1, j) by exact Prod.ext (by omega) (by omega)]
    have hand : (moveMask true (j - 1) sub &&& B) = moveMask true (j - 1) sub := by
      apply and_eq_of_bit_sub
      intro k hk
      rw [moveMask, buildBits_testBit] at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      obtain ⟨hk25, hmod, hsb⟩ := hk
      have hmem : (k / 5 + 1, k % 5 + 1) ∈ boardOf (moveMask true (j - 1) sub) := by
        simp only [boardOf, Finset.mem_filter, B5, Finset.mem_product, Finset.mem_Icc, bitIdx,
          Nat.add_sub_cancel, moveMask, buildBits_testBit, Bool.and_eq_true, decide_eq_true_eq]
        have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
        rw [hk_eq]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hk25, hmod, hsb⟩
      rw [← hTeq] at hmem
      have hB := hTS hmem
      simp only [boardOf, Finset.mem_filter, bitIdx, Nat.add_sub_cancel] at hB
      have hk_eq : 5 * (k / 5) + k % 5 = k := by omega
      rwa [hk_eq] at hB
    exact ⟨true, j - 1, by omega, sub, hsub_pos, pack5_lt _ _ _ _ _, hand, hTeq⟩

-- Canonical P-position table (indices 0..45 are instant-symmetry leaves, 46..216 inductive)
private def P_list : List ℕ :=
  [34, 99, 108, 235, 495, 1062, 3238, 33838, 34952, 34986, 35051, 35246, 35311, 36014, 101512, 101772, 101806, 101871, 103756, 111087, 171339, 241070, 241135, 507375, 1082430, 1083544, 1083578, 1084606, 1117588, 1117622, 1150364, 1150398, 1256886, 1289662, 2270673, 3248028, 3248062, 3315984, 3319358, 3320472, 3320506, 3321534, 3387292, 3387326, 7595838, 7598014, 2217, 1127, 1148, 33869, 33884, 35000, 7400, 1278, 3510, 33903, 36045, 1087704, 1151251, 3503, 7399, 7479, 39161, 39385, 40170, 40184, 40277, 68797, 69045, 70905, 73013, 101564, 101624, 101781, 102771, 103672, 103896, 105749, 105780, 105880, 112080, 1084822, 1087827, 1087829, 1087836, 1088852, 1116597, 1118588, 1119642, 2268433, 1535, 3575, 4030, 34302, 103727, 103735, 1082495, 1082619, 1083643, 1083646, 1084637, 1087799, 1118108, 1119543, 1119606, 1152279, 1159571, 2209200, 2272657, 3256752, 3319248, 104254, 114160, 1118715, 1160658, 3288436, 7576848, 47607, 47867, 102333, 103934, 105723, 105725, 143099, 236924, 241075, 241078, 241276, 1084351, 1089342, 1117687, 1120126, 1121719, 1151870, 1152319, 1154524, 1191674, 1223294, 3249020, 3249949, 3285755, 3321498, 7577972, 8191, 111359, 237371, 245240, 310007, 1088767, 1088895, 1126911, 1154940, 1159671, 1159678, 1159931, 1162738, 1253151, 1261048, 1261304, 1285438, 1288956, 1289914, 1293048, 1325815, 1358551, 1390295, 2272955, 2274803, 2338489, 3288763, 3324633, 7649877, 105983, 245235, 1150463, 1154558, 1154879, 1162748, 1256951, 1257213, 1523231, 3252125, 3257278, 3292659, 3356409, 3388284, 6602357, 7581112, 7714288, 64511, 1122303, 1161727, 1161983, 2537087, 1555955, 3248127, 3338174, 3653306, 7716414, 7781979, 7847408, 13090419, 131071, 507647, 1294079, 1556222, 3273727, 3325695, 5619327, 7722878, 7790427, 7855899, 3387391, 7598079, 7860159, 16240639, 7864319]

private def instWits : List (Bool × ℕ × ℕ) :=
  [(true,0,0), (false,24,24), (false,24,60), (false,24,26), (false,24,26), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (false,26,26), (false,26,26), (false,26,26), (true,0,0), (false,26,26), (true,0,0), (true,0,0), (false,26,26), (false,86,86), (false,26,60), (false,60,26), (true,0,0), (false,26,26), (false,26,26), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,24,24), (true,0,0), (true,0,0), (true,90,64), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0), (true,0,0)]

private def checkInst : ℕ → List (Bool × ℕ × ℕ) → Bool
  | _, [] => true
  | i, (isT, a, b) :: rest =>
    let B := P_list.getD i 0
    (if isT then checkTransInv a b B else checkEvenInv a b B) && checkInst (i + 1) rest

set_option maxRecDepth 20000 in
private lemma inst_ok : checkInst 0 instWits = true := by decide +kernel
private lemma inst_len : instWits.length = 46 := by decide +kernel

private lemma checkInst_sound : ∀ (start : ℕ) (wits : List (Bool × ℕ × ℕ)),
    checkInst start wits = true → ∀ j < wits.length, grundy (boardOf (P_list.getD (start + j) 0)) = 0
  | _, [], _, _, hj => by simp at hj
  | start, (isT, a, b) :: rest, h, j, hj => by
    simp only [checkInst, Bool.and_eq_true] at h
    cases j with
    | zero =>
      simp only [Nat.add_zero]
      cases isT
      · exact grundy_of_checkEvenInv h.1
      · exact grundy_of_checkTransInv h.1
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      have hr := checkInst_sound (start + 1) rest h.2 j' hj'
      rwa [show start + (j' + 1) = start + 1 + j' by omega]

private lemma inst_P (i : ℕ) (hi : i < 46) : grundy (boardOf (P_list.getD i 0)) = 0 := by
  have h := checkInst_sound 0 instWits inst_ok i (by rw [inst_len]; exact hi)
  simpa using h

-- Single-step reply checker
private def checkOneStep (maxIdx B1 code : ℕ) : Bool :=
  let repCol := (code &&& 1) == 1
  let repLine := (code >>> 1) &&& 7
  let repSub := (code >>> 4) &&& 31
  let symTrans := ((code >>> 9) &&& 1) == 1
  let symR := (code >>> 10) &&& 127
  let symC := (code >>> 17) &&& 127
  let tgt := code >>> 24
  let R := moveMask repCol repLine repSub
  decide (repLine < 5) && decide (1 ≤ repSub) && decide (repSub < 32) &&
  decide (symR < 120) && decide (symC < 120) && decide (tgt < maxIdx) &&
  ((R &&& B1) == R) &&
  (applySymm symTrans symR symC (B1 ^^^ R) == P_list.getD tgt 0)

private lemma checkOneStep_sound {maxIdx B1 code : ℕ} (h : checkOneStep maxIdx B1 code = true)
    (hP : ∀ t < maxIdx, grundy (boardOf (P_list.getD t 0)) = 0) :
    grundy (boardOf B1) ≠ 0 := by
  unfold checkOneStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hl, hs1⟩, hs2⟩, hsr⟩, hsc⟩, htgt⟩, hand⟩, hsym⟩ := h
  have hleg := moveMask_legal hl hs1 hs2 hand
  have h0 : grundy (boardOf B1 \ boardOf (moveMask ((code &&& 1) == 1) ((code >>> 1) &&& 7) ((code >>> 4) &&& 31))) = 0 := by
    rw [← boardOf_xor_eq_sdiff hand, ← grundy_applySymm (((code >>> 9) &&& 1) == 1) hsr hsc, hsym]
    exact hP _ htgt
  exact grundy_ne_zero_of_move _ _ hleg h0

private def allMoves : List (Bool × ℕ × ℕ) :=
  [false, true].flatMap fun isCol =>
    (List.range 5).flatMap fun line =>
      (List.range 31).map fun s => (isCol, line, s + 1)

private lemma mem_allMoves {isCol : Bool} {line sub : ℕ}
    (hl : line < 5) (hs1 : 1 ≤ sub) (hs2 : sub < 32) : (isCol, line, sub) ∈ allMoves := by
  unfold allMoves
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, List.mem_range,
    List.mem_map, Prod.mk.injEq]
  refine ⟨isCol, ?_, line, hl, sub - 1, by omega, rfl, rfl, by omega⟩
  cases isCol <;> simp

private def checkMoves (maxIdx B : ℕ) : List (Bool × ℕ × ℕ) → List ℕ → Bool
  | [], _ => true
  | (isCol, line, sub) :: ms, reps =>
    let M := moveMask isCol line sub
    if (M &&& B) == M then
      match reps with
      | [] => false
      | code :: rest => checkOneStep maxIdx (B ^^^ M) code && checkMoves maxIdx B ms rest
    else
      checkMoves maxIdx B ms reps

private lemma checkMoves_sound (maxIdx B : ℕ) :
    ∀ (ms : List (Bool × ℕ × ℕ)) (reps : List ℕ), checkMoves maxIdx B ms reps = true →
    ∀ m ∈ ms, (moveMask m.1 m.2.1 m.2.2 &&& B) = moveMask m.1 m.2.1 m.2.2 →
    ∃ code, checkOneStep maxIdx (B ^^^ moveMask m.1 m.2.1 m.2.2) code = true
  | [], _, _, _, hm, _ => by simp at hm
  | (isCol, line, sub) :: ms, reps, h, m, hm, hand => by
    unfold checkMoves at h
    rcases List.mem_cons.mp hm with rfl | htl
    · dsimp only at hand
      rw [if_pos (beq_iff_eq.mpr hand)] at h
      cases reps with
      | nil => simp at h
      | cons code rest =>
        simp only [Bool.and_eq_true] at h
        exact ⟨code, h.1⟩
    · split_ifs at h with hcur
      · cases reps with
        | nil => simp at h
        | cons code rest =>
          simp only [Bool.and_eq_true] at h
          exact checkMoves_sound maxIdx B ms rest h.2 m htl hand
      · exact checkMoves_sound maxIdx B ms reps h m htl hand

private def checkChunk : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | idx, reps :: rest =>
    checkMoves idx (P_list.getD idx 0) allMoves reps && checkChunk (idx + 1) rest

private lemma checkChunk_sound : ∀ (start : ℕ) (cs : List (List ℕ)),
    checkChunk start cs = true → ∀ j < cs.length,
    ∃ reps, checkMoves (start + j) (P_list.getD (start + j) 0) allMoves reps = true
  | _, [], _, _, hj => by simp at hj
  | start, reps :: rest, h, j, hj => by
    simp only [checkChunk, Bool.and_eq_true] at h
    cases j with
    | zero =>
      exact ⟨reps, by simpa using h.1⟩
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      obtain ⟨r, hr⟩ := checkChunk_sound (start + 1) rest h.2 j' hj'
      exact ⟨r, by rwa [show start + (j' + 1) = start + 1 + j' by omega]⟩

private lemma from_chunk {start i : ℕ} {cs : List (List ℕ)}
    (hchk : checkChunk start cs = true) (hge : start ≤ i) (hlt : i - start < cs.length) :
    ∃ reps, checkMoves i (P_list.getD i 0) allMoves reps = true := by
  obtain ⟨r, hr⟩ := checkChunk_sound start cs hchk (i - start) hlt
  exact ⟨r, by rwa [show start + (i - start) = i by omega] at hr⟩

private def chunk0 : List (List ℕ) := [
  [4724818,49234,55362,3963024,55440,49280,7864369,4724818,3963024,3963008,7864369,55440,49234],
  [83886114,3932273,792626,16777236,6194,24673,30738,30832,83886096,6224,16777280,83886114,30832,30816,16777280,786483,24672,3932192,3932273,83886096,786513,16777236],
  [85983266,85196834,2365490,84934690,1579058,792626,30738,31168,84934912,792960,33554688,31168,33554688,3932544,84934912,85983266,85196834,84934690],
  [84942882,4718801,4718785,3932369,3932353,24769,36884,84942864,37072,30928,84942882,37072,37056,30928,30912,24768,3932288,84942864,4718801,3932369],
  [85991458,85205026,5505217,84942882,4718785,3932353,36884,84943104,37312,31168,37312,31168,3932544,84943104,85991458,85205026,84942882],
  [134348818,134217746,61522,134217984,85985316,61824,85985346,34734116,134217984,34734116,3963264,85985346,85985316,134348818,134217746],
  [20740193,776501316,773355588,7864436,773380132,4718708,1572980,1579108,776525890,773380162,7870578,773355554,4724850,1579122,1572962,776501316,776525890,20740224,773355588,773380162,17594496,773380132,773355554,16808064,20740193],
  [805306434,806092834,85983330,54394900,85196898,84410466,2365554,54263828,84934754,84148322,1579122,20709473,792690,6258,30802,774897984,806092864,817632,805306400,31200,83886464,6592,54264064,774897984,54264064,20709760,805306434,806092864,85983285,806092834,805306400,85983283,54394900,54263828],
  [33691858,775821458,774142082,100663426,90226834,88105057,33585170,33585504,772569376,776476928,100663552,90226976,85196883,33691680,810836032,806879298,35258421,33585504,810836032,88105280,33691858,806879298,85196994,775821458,772569376,35258420,100663552,100663426],
  [117440546,33554641,84942898,788793364,84156466,4718833,4718817,788531220,83894322,3932401,3932385,16777409,33554962,24801,30881,33555152,117440528,83894416,788531328,788529280,117440546,33555152,84942899,788531328,84936755,37104,37088,788529280,84934707,30960,30944,16777408,33554464,24800,3932320,33554641,117440528,84934801,788793364,788531220]
]
set_option maxRecDepth 20000 in
private lemma chk0 : checkChunk 46 chunk0 = true := by decide +kernel
private lemma len0 : chunk0.length = 10 := by decide +kernel
private def chunk1 : List (List ℕ) := [
  [151787554,151281684,778046018,100687894,33561187,83912756,83918884,151787536,88080593,33560721,151281728,83919056,83912896,100688000,151787554,151281728,776501888,100688000,33560674,87294005,88080450,151787536,83919056,33561232,151281684,88080593,87294145,100687894],
  [238962710,238831638,20740481,419430468,419436580,37886337,419436610,419430434,37880193,238831872,238825728,238831872,238825728,20740480,419430468,419436610,37886848,419436580,419430434,37880704,238962710,238831638],
  [420479014,138543505,135398454,234911768,134249526,134250881,134251542,782893840,782109456,134251824,420478992,134249744,234912000,420479014,134251824,134251808,234912000,135397523,134250784,138543136,138543505,420478992,135397649,782109456,782893840,234911768],
  [100925493,873512980,33560786,51929140,100925506,772544658,93372498,51142708,100663426,773331026,90226834,16783570,88105057,33585201,33585170,33585392,100925520,93372528,100663440,90226864,788535424,16783552,873512992,58196049,51142784,100925493,33585392,33585376,873512992,58196004,88105168,24641619,873512980,58196049,24641649,51929140,100925520,100925456,51142708,100663440,100663312],
  [792510546,789364834,16808053,788578402,17594483,20740209,20740193,792516688,789370976,16783477,788584544,17569907,20715633,20715601,792492112,789346400,16777333,788559968,17563763,20709489,20709425,792510546,792516688,20709492,792492112,20715634,20740208,20740192,789364834,789370976,17563764,789346400,17569906,17594480,17594448,788578402,788584544,16777332,788559968,16783474,16808048,16807984],
  [54401170,51255442,35520628,50469010,35258484,772145236,774273092,872439826,35127412,771776596,90464308,772562996,87318612,35182673,35182612,872440064,54401073,50468928,35182960,771782992,90464560,772569392,87318864,806879248,35127568,54401170,872440064,54401154,35182960,35182944,776520000,776869952,51255442,771782992,774535248,50469010,772569392,774273072,54401073,872439826],
  [858792018,151568466,238956562,151306322,238825490,20740273,20740257,238825744,822483045,152092928,823269475,151306496,83943824,83937664,823269474,822483042,37879985,809244754,858792018,238825744,238825728,809244754,37886066,20740496,20740480,822483045,823269474,92274865,823269475,822483042,89129137,151568466,151306322],
  [238956599,151568578,238956674,151306434,238825602,83937506,774930498,152354871,151568439,857784448,238825744,152092928,151306496,83937664,152330295,151543863,807692416,809244866,238956599,809244866,37886178,152354871,152330295,152461440,151568439,151543863,151675008,151568578,238825744,238956560,151306434],
  [238825569,54264421,20740321,774899828,150995028,778052179,823705651,151001124,84150388,84156516,774905970,151001170,774906419,823681107,150994978,84156530,84150370,872415264,774899828,774905970,238825504,872415264,774897764,774903906,20740256,238825569,150995028,774906420,151001170,778052146,91226337,778052114,823705651,823681107,54264448,54264421],
  [238956641,238825569,20740321,858785876,789373312,856430660,788586880,855644196,85985396,85991524,858792018,789348736,856424514,788562304,855638050,85991538,85985378,872415488,858785876,858792018,238825728,872415488,37879924,37886066,20740480,789373312,789348736,92274913,788586880,788562304,89129185,238956641,238825569]
]
set_option maxRecDepth 20000 in
private lemma chk1 : checkChunk 56 chunk1 = true := by decide +kernel
private lemma len1 : chunk1.length = 10 := by decide +kernel
private def chunk2 : List (List ℕ) := [
  [859048020,151674964,777681089,151019604,778838627,84174964,84181092,780015825,822214756,51255318,151674965,789848226,856973376,824049763,151019776,84181328,84175168,51255458,859048020,151674965,774930752,51255458,38666356,774928704,38666340,780015825,789848226,778838800,151674964,824049763,151674900,822214756,151019604],
  [808460370,842793057,859576338,155064369,155064338,771885108,778072642,154933297,154933266,771754036,778070594,33585777,33585761,87064657,87064596,154933520,778068880,808460304,87065040,776477584,771754304,773355856,808460370,154933520,154933504,87065040,87065024,33586064,89137205,776477584,773355856,789577984,842793057,778068880,89137265,155064369,154933297],
  [155064466,844390481,778072770,154957873,154957842,88113265,88113249,154958096,843579489,778857280,155064369,155064336,88350833,88350801,51511491,779225201,51511334,51511348,155064466,154958096,154958080,51511491,88350930,88113488,88113472,779225201,51511348,51511316,844390481,843579489,772147252,155064369,154957873],
  [855646306,771891314,235810850,771760242,235679778,779665970,17594531,809240660,235680016,779666304,842799201,87089552,822489156,771760384,842799186,822489186,809240594,789346688,855646306,809240660,862724130,842799186,859570242,774929280,92274851,235680016,789346688,17594768,842799201,822489186,89131121,771891314,771760242],
  [855902308,772147316,774535363,771778676,778863201,151314452,87326804,843579476,822227044,51255334,151314752,771785040,772147285,843579489,87327056,822227074,771778816,51255442,855902308,843579476,779753667,151314752,861435968,778863376,778863360,771785040,51255442,774535248,772147316,843579489,772147252,822227044,771778676],
  [859576481,155064481,235012114,154933409,234881042,33585889,16838738,234881344,118620355,16839104,808466514,805320786,773361984,808460370,805314642,773355840,234881344,808466514,154939648,808460370,154933504,87065024,89137205,805320786,805314642,118620226,859576481,118620355,89137377,155064481,154933409],
  [235012146,234881074,16838770,856430755,859576481,234881280,876684032,85991651,89137377,16839040,791714176,788568448,33960050,791708032,788562304,33953906,856430755,791714176,859582498,791708032,859576354,89137266,89137250,859576481,788568448,856436754,788562304,856430610,85991538,85991506,876684032,235012146,234881074],
  [235274293,861173905,235012226,154957969,234905666,88113361,16838850,234905872,155064465,16838992,154964240,151818512,33591632,154958096,151812368,33585488,235274293,154964240,154964224,154958096,154958080,88113488,88113472,151818512,151812368,84967760,861173905,234905872,235274256,155064465,154957969],
  [775829682,772683954,235018370,234911794,782762658,782787218,772577314,775723312,772577584,234912000,235018288,782787360,782762768,772683808,50724918,772931763,776077489,50724932,775829682,775723312,135397555,772931763,826046720,826153090,138543155,772683954,772577584,138543281,776077489,822900992,823007362,135397425,50724918,235018288,234911794],
  [774172786,773386354,100696082,100696448,862718145,856436804,859570369,859584532,856438804,33960020,856438882,788568448,33960050,855646306,789348736,34740338,100696448,856438882,859584578,855646306,862724130,859570242,92274851,862718145,789348736,92274913,859570369,788568448,89131233,774172786,773386354]
]
set_option maxRecDepth 20000 in
private lemma chk2 : checkChunk 66 chunk2 = true := by decide +kernel
private lemma len2 : chunk2.length = 10 := by decide +kernel
private def chunk3 : List (List ℕ) := [
  [774172898,100696119,100696194,152711269,152967331,152711236,100696448,856436804,859584532,33960020,859584706,152711266,33960162,862724258,152967266,34740450,859584706,862724258,774933047,152711269,152967266,152967234,152967331,152711266,152711202,774172898,100696448,100696320,100696119],
  [235274325,773468276,235274308,773337204,234905668,782002772,773388324,51255350,776534352,773388624,773468245,234905872,782003008,824049702,773337344,843579476,780015825,51255426,235274325,776534352,776534336,843579476,779753667,778863376,778863360,773388624,780015825,778838800,773468276,234905872,235274256,51255350,773337204],
  [774279284,772575348,772577332,235274325,151926836,33697908,152174787,863267009,151926914,860362913,860368914,857223186,33697938,855902308,152174644,35520628,235274325,152174787,776534336,855902308,779753667,861435968,778863360,863267009,152174644,152174612,774279284,860362913,235274258,151926836,772575348],
  [235274341,152604772,33591412,152711268,856436836,33960052,155856997,152711269,864893056,235012151,155750656,152604928,33591680,155850853,152705125,781582436,155856997,155850853,156112962,152711269,152705125,152967234,152711268,235012151,235274368,235274341,856436836,235012164,152604772],
  [100958309,243151041,777425108,774172775,777294036,774303845,781193924,774172804,242888867,774303970,777293927,774172898,777424997,781193922,777293954,844415170,841244868,58226944,242888867,844415170,243150882,243151041,841244868,242888724,777425108,774303970,100958464,777294036,774172898,100696320,100958309],
  [779223489,842028627,419979284,808460883,151813142,88105409,84975668,840436788,805317203,117580836,419979360,117580994,84975968,151813408,151812384,419979360,151813408,778440787,151812384,778438739,33585504,88105280,779223489,117580994,778436993,842028627,840436788,776608129,805317203,808460883],
  [420479075,777681297,421576738,842799699,862718498,774928769,83951778,421576752,823010403,83951920,420765744,823790691,84189488,774932784,774930736,420479075,774932784,135398515,774930736,135397491,774928672,777680928,777681297,421576752,421576720,420765744,420765712,420478992,135397649,823790691,823010403,842799699],
  [855647843,777681297,421576738,809241173,862724642,774928769,83951778,421576784,822217828,83951952,420765776,822224034,84189520,151675989,151674965,855647843,151675989,774932800,151674965,774930752,774928704,38666340,421576784,420765776,824052804,777681297,822224034,151675926,822217828,809241173],
  [856440419,855647843,421576738,104857985,861932162,862724642,83951778,421576896,838863972,83952064,420765888,838870178,84189632,774932928,774930880,774932928,774930880,104857856,421576896,420765888,855647872,856440419,838870178,858789504,855647843,838863972,861934144,104857985],
  [420765748,842013284,84189300,419692628,838862436,85213300,855647843,842026581,420765760,838876771,419692578,38666689,38666625,859050068,859048020,855647843,859050068,774932800,859048020,774930752,38666356,38666340,419692628,842026581,779753857,420765748,838876771,777419137,838862436,842013284]
]
set_option maxRecDepth 20000 in
private lemma chk3 : checkChunk 76 chunk3 = true := by decide +kernel
private lemma len3 : chunk3.length = 10 := by decide +kernel
private def chunk4 : List (List ℕ) := [
  [422842450,423129137,423129106,789606595,859333186,88113457,88113441,423129168,422842417,422842384,789844163,856188480,88351025,88350993,779225393,779223345,51511491,422842450,423129168,423129152,51511491,88350930,88113488,88113472,779225393,779223345,51511320,423129137,422842417,859338256,789844163,789606595],
  [419438754,155320609,134358194,857479842,134227122,860930594,134251570,861723520,860930944,134251968,776078272,422586432,419438656,134227264,838874274,151913527,155058231,861723520,155058231,155320448,860930944,151913527,152175744,419438754,838874274,775295543,155320609,776078272,151913510,857479842],
  [855647426,151135426,419981380,151004354,776534849,863267394,780016258,152968339,780016544,151004416,861436800,419981472,781586579,806103234,155500599,861436800,155500599,155607168,855647426,806103234,152968258,152968339,419981472,855903872,151135426,780016544,151135298,151004354],
  [236060995,779256529,235713572,771899508,860626006,235713808,426774550,423626945,424747024,138546385,138546321,423626836,855928404,773724483,773730420,236060995,860626006,424747076,423626836,138546292,423626820,138546276,235713808,773730420,236060688,423626945,855928404,779250448,771899508,779256529],
  [889192578,58589297,58589281,55443569,55443553,790626402,85983458,54657137,54657121,789840034,85197026,789053634,84410594,807690258,2365682,67108884,876658706,58220641,84934882,55074913,84148450,790126658,1579250,54288481,83886306,789340290,792818,788553858,6386,83910802,30930,807690464,789602720,84959712,788816320,84173280,790102336,1604080,788554176,83911136,789315968,817648,788529536,31216,83886480,6608,67109120,889192578,807690464,876658944,67109120,58327091,54288768,54657152,58589297,789602720,58327121,55443569,788816320,55181393,54657137,788554176,54394961,67108884],
  [905969698,906125330,33691890,789059810,775821490,772675762,774142114,788535522,100663458,100688018,90226866,16783602,791705730,788560002,16808130,906125344,905969680,33585520,788822368,775715120,772569392,773331232,788560224,100688160,100663568,90226992,16808304,791681280,788535552,16783680,51511411,54657137,54657073,905969698,906125344,54657076,51511411,792985746,792748304,54657060,906125330,905969680,51511348,54657137,789840034,789602592,51511316,789059810,788822368,50724916,788560224,788535522],
  [805312962,906232066,33954258,905969922,33692114,101187778,96518354,906100866,33561042,100925762,93372754,100663682,90227090,808482834,33585426,808483264,906363136,33978848,906100992,33716704,101187776,96518368,905969792,33585632,100925760,93372768,100663680,90227104,805312544,33560864,893411584,890241282,62128181,808483264,893411584,880984096,805312962,890241282,880853010,906232066,906363136,101187639,905969922,906100992,101187637,906100866,905969792,100925493],
  [118620386,117833954,85991666,117571810,85205234,84418802,824467586,117440738,84943090,84156658,33567346,83894514,33561266,33555154,83918994,841244896,822108608,84967904,822895008,84181472,117571639,33567584,823681376,83919328,117833781,33561504,118620211,33555392,117440768,83894656,889194626,889192578,841244896,889194626,876683520,889192578,876658944,58327091,54657152,118620386,822108608,58327233,117833954,822895008,55181505,117571810,823681376,54395073,117440738],
  [218112130,773389041,101711926,772578033,100927572,236515521,773386386,771785457,100671634,235704481,772575316,234911841,771782710,134250721,773388306,773388528,218112016,100671632,772577520,218368016,100927568,771784944,219152400,101711920,218112130,773388528,100671543,772577520,100927573,234911936,773386899,771784944,101712019,235704480,772575829,236515424,771783223,134250720,771785344,773389041,219152400,101712017,772578033,218368016,100927569,771785457,218112016,100671537],
  [218243202,863267025,863267009,860119249,860119233,138543345,138543329,771785457,100671634,235704481,772575316,234911841,771782710,134250721,773388306,773388656,218243088,100671760,772577648,922890370,772575536,771785072,923670658,771782992,218243202,773388656,773388640,772577648,152174739,234912064,776613973,771785072,151390293,235704608,779753619,860119120,860119104,134250848,138543200,863267025,923670658,152174673,860119249,922890370,151390353,218243088,771785457]
]
set_option maxRecDepth 20000 in
private lemma chk4 : checkChunk 86 chunk4 = true := by decide +kernel
private lemma len4 : chunk4.length = 10 := by decide +kernel
private def chunk5 : List (List ℕ) := [
  [402653218,838861105,118629426,923143188,117842994,33948113,33948097,922881044,117580850,33685969,33685953,789053825,805310994,5505521,5505505,922749972,117449778,33554897,33554881,788791681,805308946,4719089,4719073,788529537,805306898,3932657,3932641,16777665,33555233,25057,31137,838861616,402653200,117450000,922750208,922748160,922747136,402653218,838861616,118629427,922750208,118623283,33948624,33948608,922748160,118621235,33686480,33686464,788533632,805310496,43504,43488,922747136,118620211,33555408,33555392,788531584,805308448,37360,37344,788529536,805306400,31216,31200,16777664,33554720,25056,3932576,838861105,402653200,118620433,923143188,922881044,922749972],
  [117843058,37880305,37880289,50463169,775029153,35938785,824470548,50332097,774898081,35152353,823684116,788554113,808452626,83911073,83919137,808453008,839647537,838867728,923143188,805309200,117834001,117842960,823684400,823682352,823681328,117843058,808453008,117843042,823684400,117836898,83927472,83927456,823682352,117834850,83921328,83921312,788558208,806096930,83915168,774902016,823681328,117833826,83919280,83919264,788556160,806094882,83913120,774899968,788554112,806092834,83911072,774897920,50331904,34734131,35152160,37879840,37880305,839647537,34734545,923143188,50463169,50332097],
  [436207650,858786097,419430450,167904278,824470611,151544097,824470564,167773206,823684179,151281953,823684132,791699841,34734706,809239058,37880402,858786608,436207632,419430448,825635121,37880752,806095632,34734992,823684400,167773440,167772416,436207650,858786608,419430451,167773440,825641042,151282976,825641026,167772416,825634898,151281952,825634882,791699840,34734195,809238560,37879891,858786097,436207632,419430449,823684400,37880241,806095121,34734481,825635121,167904278,167773206],
  [838870130,436207650,419430450,792986017,839648866,824470611,824470564,792723873,839647842,823684179,823684132,792486273,776502049,34734706,37880402,858786656,436207680,419430496,118623347,37880800,118623315,34735040,823684448,889196580,889194532,858786656,889196580,777288608,889194532,776502176,792486272,792723712,838870130,436207680,838870098,823684448,118623330,117836853,118623298,436207650,118623347,117836899,792986017,792723873],
  [437000226,858786129,838870627,939656214,805317219,151544129,777288065,939525142,805315171,151281985,776501633,100688257,776502081,809239060,83927092,437000208,808458641,805314833,858786640,808459152,83927504,939525376,939524352,437000226,858786640,838870114,939525376,805316706,151283008,777288576,939524352,805314658,151281984,776502144,100688256,776501568,809238592,89129013,437000208,808459152,805315344,858786129,808458641,89129425,939656214,939525142],
  [436469828,780016049,780016033,776870321,776870305,421576753,421576722,238850353,238850337,152099089,152099862,151312657,151313430,35182993,83951762,421576816,845171312,83951984,437256208,436469776,806881553,151313744,151312720,436469828,421576816,421576800,151313744,151313728,238856464,238856448,151312720,151312704,238850320,238850304,35182960,35182944,776520000,776869952,780016049,437256208,152174865,776870321,436469776,151388433,845171312,238850353],
  [470024450,469762306,778441666,469786754,778439618,778437570,779223938,470049024,469786880,779228096,469762176,779226048,779224000,778437504,842053056,838901184,246769717,805341632,808485312,842053056,808485312,881008676,838901184,805341632,880902164,470024450,470049024,246769716,469762306,469786880,243623988,469786754,469762176,242837556],
  [436471876,863267153,855903316,860119377,151135378,138543473,138543457,771785585,151260244,235704609,779754130,860119633,863267346,134250849,134251617,863267664,923671590,151135312,860119888,436471824,151260432,923671682,771785072,436471876,863267664,863267648,860119888,152175763,134251888,134251872,771785072,151390293,235704608,779753619,860119120,860119104,134250848,138543200,863267153,923671682,152175697,860119377,436471824,151390481,923671590,771785585],
  [155320673,151135410,862483090,940336166,155244833,826046785,151028754,151029088,436471876,863267648,218242086,825379924,806883925,151135296,152175795,436471842,825379986,218242178,943487232,151029088,152175795,861723424,943487232,155244832,826046784,155320352,155320673,436471876,855903316,218242178,824599637,806883412,152175636,151135410,436471842,824599699,218242086,940336166],
  [218244226,864100689,857224276,860930449,857480246,138543569,138543553,771785681,771785665,235704705,778969654,234912065,782109268,134250945,134251713,218244112,866437936,922893442,782109520,863267664,923673730,778969904,773388656,218244226,866437936,866437920,863267664,863267648,134251888,134251872,773388656,773388640,234912064,776613973,235704608,779753619,134250848,138543200,864100689,923673730,779753873,860930449,922893442,776614225,218244112,771785681]
]
set_option maxRecDepth 20000 in
private lemma chk5 : checkChunk 96 chunk5 = true := by decide +kernel
private lemma len5 : chunk5.length = 10 := by decide +kernel
private def chunk6 : List (List ℕ) := [
  [957349926,243151249,242894902,251688984,242763830,242819457,242840598,152632624,151846192,789070020,152608048,151821616,789070018,242840880,957349904,242764048,251689216,957349926,242840880,242840864,251689216,242888851,242819360,243150880,243151249,957349904,242888977,152632624,152608048,789069927,151846192,151821616,789069925,251688984],
  [873570358,861181140,861972193,865684052,861966049,865659540,423149761,781611716,861205714,858826465,865684050,858820321,865659538,423125153,781349570,844418258,243157217,243157089,243151073,861181140,861205714,243157046,844418258,423125188,423149762,243157030,243157217,243151073,242888801,861972193,858826465,236603446,861966049,858820321,235817014,873570358],
  [621824036,940630056,101744963,474494996,862514897,771899572,474495042,621824016,866127958,859082449,859082385,856191062,778871056,862983348,856192180,856191140,940630272,621824036,474495042,861754562,862983348,859082388,859841730,774964035,621824016,940630272,101744912,474494996,856192180,778216145,862514897,859082449,862513809,940630056],
  [251692050,251692288,861972385,235277508,861966241,235015364,423149953,235021444,235283666,235021522,235015314,861211858,243157409,243157281,861205714,243151265,243151009,251692288,861211858,243150904,861205714,243157046,423149762,243157030,243157409,243151265,242888993,861972385,235283666,235283602,861966241,235021522,235021394,251692050],
  [218145924,621824024,621031446,430256449,620763156,427086209,423938433,138552769,620763266,218146048,774203618,621031490,218402048,774310114,621824034,219186432,774566114,620763266,621031490,427919522,621824034,424749250,423938242,138552546,621824024,219186432,774964161,621031446,218402048,775070657,620763156,218146048,775326657,218145924],
  [1337806866,1337520146,247132385,218243458,940990502,940206148,774173074,218112386,940728358,939944004,773386642,100671890,845975745,842823873,773388562,1337520192,219545747,774175200,219283603,773388768,218112256,100671872,185729171,218630199,906365184,184944725,219414583,907149568,1337520192,185729171,859609536,184944725,862749088,842824128,247132256,1337806866,219414583,219283714,1337520146,218630199,218499330,218243458,219545747,218243330,218112386,219283603,218112130],
  [67139638,1295147140,1292001412,858034404,1292288036,777425140,774279412,235274436,1292025892,777294068,774148340,235012292,235018420,781193956,781218516,774172836,1295171714,1292025986,858058978,1292263458,777449714,774303986,235280578,1292001314,777318642,774172914,235018434,235012274,781218530,781193938,774148258,873595107,876740833,67139840,1295147140,1295171714,242888931,873595107,828006612,828031186,243150947,1292001412,1292025986,243151073,876740833,824860900,824885474,242888801,1292288036,1292263458,872808502,1292025892,1292001314,872546358,67139638],
  [977807442,974659682,419438818,168168549,856688354,856975058,134358258,1241514562,856687330,856974034,134227186,772932338,860119650,859832914,134251634,1463554080,1460406288,860625824,977807409,859833248,860119952,134251952,1375732256,777681840,776870832,425738288,776078256,422586416,419438640,134227248,167906359,896532769,895746211,977807442,1463554080,977807426,895746211,826415314,896532518,826415298,974659682,1460406288,974659650,896532769,823270626,895746072,823270594,977807409,167906359,168168576,168168549,1375732256,167906372,1241514562],
  [1342177304,184581174,218137732,1232077568,939844896,156418497,939582752,155632065,439930902,824888467,957350051,218400032,858801843,218137888,858795699,842028723,841247891,184583456,1359896708,184581376,1333278754,957350051,184583456,242895027,1333278754,242888883,810862818,155631778,1342177304,1232077568,243151297,1359896708,824888546,957349908,242889025,939844896,218400032,910166784,939582752,218137888,910164736,184581174],
  [973261986,1265943074,872759352,1265949440,1265943296,864126132,1098171136,155080884,151935156,151936164,1262803712,1262797568,864128178,1095025408,155081906,151936178,151935138,1258560546,1093928006,1090782278,814008498,1265949440,1262803712,858609507,1093928006,155323572,155329714,155329698,1265943296,1262797568,858611553,1090782278,152177844,152183986,152183954,973261986,1258560546,872808504,1098171136,1095025408,806914913,1265943074]
]
set_option maxRecDepth 20000 in
private lemma chk6 : checkChunk 106 chunk6 = true := by decide +kernel
private lemma len6 : chunk6.length = 10 := by decide +kernel
private def chunk7 : List (List ℕ) := [
  [872456308,872562804,977502294,974356582,235277765,973570150,236064195,239209921,239209857,977503316,974357604,235275717,973571172,236062147,239207873,239207745,977478740,974333028,235274693,973546596,236061123,239206849,239206593,977502294,977503316,239206520,977478740,239207542,239209588,239209572,974356582,974357604,236060792,974333028,236061814,236063860,236063828,973570150,973571172,235274360,973546596,235275382,235277428,235277364,872562804,872456308],
  [1164181603,1040449637,1180876930,1041236067,1177731202,807717106,841269474,186171506,1080820354,218153154,185391170,218159266,184604706,117489890,876691474,876691824,184605008,1299986448,185391408,1296840720,218421568,186171648,1177731152,1080034048,218159424,828436784,218153248,825291088,117490016,54663313,1299984433,1296838705,899678369,168951923,168951859,168165429,54657201,899684466,1164181603,876691824,876691808,899684466,54663410,876609888,54663394,1040449637,184605008,168951972,1299984433,168689767,1041236032,168951940,1041236067,185391408,168165572,1296838705,167903335,1040449568,168165508,1177731152,168951923,168689747,186171506],
  [1296054546,1354448945,186177593,1297676337,1297676306,807717234,841269602,185385266,1296865298,218415426,186177794,218159394,825291090,117490018,54687905,1296865552,1351297073,185385017,1297936433,1297936400,807723440,841275808,186177840,1296054288,218159488,185385216,218415392,825291152,117490080,55449745,1350508593,1297125425,899965073,1296314417,896794785,167772217,56230065,899709232,1296054546,1296865552,1354448928,899709232,55449970,54688176,109052019,1354448945,1351297073,219201593,1350508593,914489505,914358417,109052081,1297936433,1297125425,941259040,1297676337,1296314417,940448034,185385266,186177840,219201587],
  [1191182722,1224999186,252051538,1224737042,251789458,925524163,235012498,1224867986,251658514,924737731,234881426,923951299,234905938,842031329,16839122,1191207296,1225023760,252051536,1224761616,251789456,925499587,235037072,1224892560,251658512,924713155,234906000,923926723,234881360,842006737,16839120,1124100480,881008881,68288566,1124098432,880984305,68288564,1191182722,1191207296,252051509,1124100480,808466898,808491472,808491456,1124098432,808460754,808485328,808485312,68288707,842006978,842031552,881008676,881008881,880984305,68288705,1224999186,1225023760,252051505,1224737042,1224761616,251789361,1224867986,1224892560,251658289],
  [1308891189,1309683763,1308891202,218243298,186130082,185337538,774172914,218112226,186129058,185336514,773386482,100671730,788830325,789610675,100696210,942703040,218499189,302014784,219283635,301990176,219283603,773388768,1258291296,100696544,186129184,945830144,185336640,942678272,218112256,100671872,1295259701,1027616865,890243235,1298411571,1030756513,889454693,942703040,1295259701,1178611776,1298411571,1181751328,171835447,172097664,1308891189,218499189,186129975,1030756513,219283554,789610976,219283522,1309683763,219283635,185337399,1027616865,218499170,788830688,218499106,218243298,1258291296,218243170,218112226],
  [1258291283,1261437009,1258297378,202114626,1073872934,1077018646,872546358,202113602,1073741862,1076887574,872415286,67109477,791736434,788590706,788592738,1158422579,1161568305,895490102,202113792,791738800,788593072,788591008,1158416467,1161562193,895483958,201327360,791714224,788568496,788566432,1157627987,1160773713,872415536,1258291283,1158422579,1261443104,1158416467,1261436960,926298213,861931731,1157627987,1043339298,792519088,862724211,792494512,862718067,845951091,92274931,1261437009,1161568305,1258297360,1161562193,1258291216,923152485,862718161,1160773713,1040193554,789373360,861937777,789348784,861931633,845164657,92274929,202113792,201327360,67109760,202114626,202113602],
  [1207959637,1261437009,1258297378,186154609,186154593,1077018646,872546358,186153585,186153569,1076887574,872415286,54295281,54295265,788590706,788592738,1261443152,1164712081,1046487056,923932899,791738832,788593104,788591040,1261437008,1164705937,1046480912,923926755,791714256,788568528,788566464,892346482,1163919441,872415568,1207959637,1261443152,1163925542,1261437008,1163919398,186153744,186153728,892346482,1093664832,792519120,792519104,792494544,792494528,54295440,54295424,1164712081,1164705937,186129168,1163919441,789373392,789348816,54270864,1261437009,923932899,1207965712,923926755,1207959568,121766129,120979681,186154609,186153585],
  [1295268162,1292122434,192469049,1162139697,1297414210,1294268482,847561010,872753522,1296603202,1293457474,192469250,1080869634,826077522,822931810,50755749,896796852,896010420,814014896,1354055728,1297412224,1294266496,853078192,192469296,1144789120,1141643392,847560880,1292122144,826077584,822931872,872753408,192544883,192807025,192806961,1178867761,896010339,896796769,895486210,898660656,1295268162,896796852,192806964,192544883,1297256514,896796836,192806948,1292122434,896010420,192544820,192807025,1294110786,896010388,192544788,1354055728,898660656,50756016,1162139697,1178867761,1073792770,872753522,192469296,192469040],
  [1090527394,184583905,872554674,1074536610,192450612,1080066082,50368628,910962804,907817076,872448448,1207965845,1093673024,1090527296,872423744,910164086,907018358,192450880,222431457,222431393,219285667,50368960,910166132,907020404,192444736,222429409,222429281,219283555,50362816,910962804,910164086,222429270,910166132,222431316,184581687,222431300,907817076,907018358,219283558,907020404,219285604,184557111,219285572,1090527394,222431457,1308897318,222429409,1308891172,1191444514,876708407,184583905,1207965845,184581825,1074536610],
  [1293074579,1279262913,1350049810,222331089,222331073,104890609,104890593,1074865829,1293625392,1084826368,1292814384,1081656064,167833872,50393392,910844022,1158676534,189307152,1292003376,167917762,910059713,51155248,910059700,1159465012,188514576,1292263472,168173762,910844097,51935536,1293074579,1074865829,1284780068,910844022,1326454822,944587024,944587008,910059700,1327247396,943776016,943776000,222331152,222331136,104890672,104890656,1279262913,1158676534,1293885456,1159465012,1293074448,1259339792,774963953,1293625392,1292263472,944373953,1292814384,1292003376,943589569,222331089]
]
set_option maxRecDepth 20000 in
private lemma chk7 : checkChunk 116 chunk7 = true := by decide +kernel
private lemma len7 : chunk7.length = 10 := by decide +kernel
private def chunk8 : List (List ℕ) := [
  [1292263573,1293074579,1350049810,335882306,225501345,222331073,104890593,914276470,335882496,192477472,185345747,171847828,167833920,50393440,911106166,336666880,189307200,184553141,171847826,168595744,51155296,272398592,906764498,188514624,905971892,188512544,218234983,51935584,914276470,911106166,171847783,272398592,225501472,222331200,104890720,1292263573,336666880,1293885504,906764498,185343591,1165494292,185345666,1293074579,335882496,1293625376,905971892,184551015,1162354706,184553092,185345747,184553141,218234982,335882306],
  [1084326487,1081181845,1084326532,1078011541,1085088514,1081918210,50393394,911749300,908603572,1350074624,222437601,222437569,219291843,50393536,910965042,907819314,1350885504,222693601,222693537,219547811,50500032,910172466,907026738,1354055744,223477985,223477857,220332131,50756032,911749300,910965042,223477846,910172466,222693524,222437650,222437634,908603572,907819314,220332134,907026738,219547812,219291938,219291906,1084326487,223477985,944791745,1081181845,222693601,944007361,1078011541,222437601,943769761],
  [1561463844,880984497,838870482,894460305,436208002,822486482,419430802,893673873,436470082,822224338,419692882,892887425,855639954,925527076,419979538,893411729,436732098,822093266,419954898,892625281,855638930,924740644,419717266,892363137,855640914,923954212,419455058,808477089,34735058,842793746,822117634,838895088,822511088,419455408,822248944,419717488,436732176,419954992,822117872,419979504,436469904,419692720,436207696,419430512,839648048,34735056,923954592,1511133220,1511131172,1561463844,838895088,838895072,1511133220,184943669,838893024,842049984,1511131172,184942645,838892000,842043840,68288595,893411584,808477120,880984096,880984497,923954592,68288897,894460305,822511088,184942865,893673873,822248944,184680721,893411729,822117872,184549649],
  [1059242273,1059111201,958447713,1057120577,914651521,911505793,868802913,1056989505,913865089,910719361,865657185,956325985,861962593,858816865,37911009,1191192147,453509188,824501728,453247044,823715296,402653284,823709024,1191987767,454033666,823297504,453247234,822511072,402653570,822504896,889203090,889201042,1191192147,1191987767,956326272,889203090,186915895,185730131,858819008,889201042,186914871,185729107,858816960,910719296,817158496,809269696,37911008,1059242273,454033666,185729345,1059111201,453247234,184942913,1057120577,453509188,186915105,1056989505,453247044,186128673],
  [486539298,486694930,469762098,1442841138,824861939,828006769,778441458,926703953,905970338,906125970,778437362,51512050,822109411,825254241,54657730,486694944,486539280,469762096,1445987888,824050931,827195761,779225968,926810465,906126112,905970448,779223920,54657904,822215891,825360721,51512128,1442840627,1445987377,168168501,922778976,925923664,486539298,486694944,469762099,1442840627,825382130,825275760,778440947,925923664,905969827,906125459,778436851,51511539,825360610,825254240,54657219,486694930,486539280,469762097,1445987377,822230258,822123888,779225457,922778976,906125601,905969937,779223409,54657393,822215890,822109520,51511617,1442841138,1445987888,168168500,926810465,926703953],
  [188875105,436216226,855647666,940991667,940991651,151135666,862483346,940729523,940729507,151004594,862481298,906756994,779754418,863267634,151029010,1476419872,1395655552,855672288,219546803,151160288,219546771,863269824,219284659,151029216,219284627,863267776,906756992,862481248,436215872,151004480,185730227,1560675366,891293859,1560675396,1343430707,1476419872,185730227,977832256,1343430707,1095811136,897605779,188874784,188875105,1395655552,1343430680,1560675396,219284770,219415607,219284738,436216226,1560675366,1208225298,940991667,219546803,219415715,940729523,219284659,219153571],
  [486539332,1147928897,1180698242,167912658,439906388,1174560792,974022692,1174561377,168590483,1181483538,168590374,221280577,789612755,822121588,822123620,1147929408,977014897,977014865,171841841,171841809,792994161,167912512,168953043,974022768,168952979,486539280,439906384,822123888,822121824,168590640,1174560864,486539332,1147929408,1181639424,168953043,439906389,1174561536,977014850,1174560864,171841682,1181483040,171841666,221280576,792994002,826933365,827195493,1147928897,974022768,974022736,168590640,168590608,789612912,168952852,167912658,977014897,167912594,486539280,439906385,827195761,826933601,171841841,1174561377],
  [188875169,1295261239,856440242,1308892818,151928242,978618529,867273394,1308891922,151797170,977832097,867248946,1128042520,866437938,782894002,783156114,1308892727,1395923840,856464864,973103456,1477314592,218762325,866440096,973234400,1477183520,218500181,866438048,436994195,783156192,437008416,151797024,1028665633,185730227,1560677444,185730099,185729203,1308892727,185730227,977832256,185729203,1178636544,897605779,188874784,188875169,1395923840,185730102,1560677444,436994434,823297504,185730070,1295261239,1028665633,218500386,1308892818,973103456,185467958,1308891922,973234400,185336886],
  [452993154,1762668566,219284534,1761875988,218500180,866437553,866437537,1761607698,218244242,863267281,863267265,860119505,860119489,138543601,138543585,1577058328,218113170,773389297,773389281,772578289,772578273,236515777,864101025,771785713,771785697,235704737,860930753,234912097,860119745,134250977,134251745,1761607808,452993040,218113296,1761876032,453249040,218369296,1762668576,454033424,219153680,1577058560,452993154,1761607808,218244151,1761876032,218500181,866438064,866438048,1762668576,219284627,863267792,863267776,860120016,860120000,134252016,134252000,1577058560,219283603,773388784,773388768,772577776,772577760,234912192,864100512,771785200,771785184,235704736,860930240,236515680,860119232,134250976,138543328,1762668566,454033424,219283729,1761875988,453249040,218499345,1761607698,452993040,218243345,1577058328],
  [1359374436,1359112292,973520994,339501080,186154038,171735425,218137636,503316548,222429633,437792868,1299198784,437006436,1449397824,805322868,1360159426,218138048,1477183554,503316514,1228301056,437006498,805322978,1359112805,1299198273,186154304,339501312,1360159426,1359112805,977170624,339501312,186154551,171735424,222429250,503316548,218138048,437792869,1299198273,437786725,1449397268,805323381,1359374436,222429633,1477184036,503316514,1228300312,437786787,805323491,1359112292,1299198784,186154817,339501080]
]
set_option maxRecDepth 20000 in
private lemma chk8 : checkChunk 126 chunk8 = true := by decide +kernel
private lemma len8 : chunk8.length = 10 := by decide +kernel
private def chunk9 : List (List ℕ) := [
  [1483392050,1162139937,973261122,1496619090,1461485586,168197285,822934882,1311776343,1231034937,187047077,1297256769,978600084,1344743448,187046982,1359749731,1315095296,1231035136,845171892,973260960,977814548,822934944,839662756,977814866,192807265,192807201,1359747874,978600018,839662962,839660898,187047026,1295268162,1311776343,977814866,977814850,1295268162,192806964,1297256514,192806948,1483392050,1231034937,942458021,192807265,941647013,220202149,941777990,1297256769,187047026,220202083,1162139937,1359747874,1294999106,1496619090,1359749731,1298143810],
  [1360011554,1297256833,626092193,1497696417,940862628,1496905750,858322226,1497409697,1395931684,1229492248,152892722,940469412,470581266,151057714,151059730,470581664,1483480960,858324448,1478232672,151059936,1359749248,151057856,1395931936,219548787,219548723,1496905920,1161565888,889720996,1229492544,470581664,1496905920,626092128,1229492544,1313814784,1297256512,776110560,1360011554,1483480960,219548836,1395931936,940862551,219417687,219548804,1297256833,1161565888,1161565824,1497696417,219548787,219417699,1497409697,1478232672,218117284],
  [1798750978,1337526946,235021746,1337520930,234890674,962633778,234915122,1337528887,1337526839,252054613,1063391286,1337528960,1337526912,235046336,1063260214,1337522944,1337520896,234915264,440140161,440160278,437014566,234890560,1191447842,185730467,188876193,188876065,185729443,188875169,188874913,1337528887,185730467,188874808,185729443,188875830,440140162,188875814,1337526839,188876193,185729080,188875169,185730102,436994434,185730070,1798750978,1191447842,252054578,1337526946,1063391286,1095812864,1337520930,1063260214,1095811712],
  [503712836,961593745,252054612,1225395284,1337832066,859617233,859617217,1225133140,1337807618,859611089,859611073,959472001,962633748,422607297,859610433,1337832080,1337807632,923936131,962634128,503712784,252054608,1225395797,1337831569,1337831440,1225133653,1337807121,1337806864,503712836,962634128,252054613,1225395797,1337831462,859616720,859616704,1225133653,1337806888,859610576,859610560,959472000,961593408,422607296,859610944,1337831569,1337807121,923936130,961593745,503712784,252054609,1225395284,1337832080,1337831952,1225133140,1337807632,1337807376],
  [1498662994,1495517282,867276146,973088098,621342818,621344850,427919666,1494783074,1487711266,1487449106,431073394,234943858,869851954,869845810,234945858,1497872528,1494726816,864134576,973112736,621344928,621342864,431073584,1493965984,1484539936,1484277776,427919536,234945968,870925104,870918960,234943872,1178881073,1179691057,192545075,192807217,192806961,1498662994,1497872528,192806968,192545075,1464756258,1463943200,192806952,1495517282,1494726816,192544824,192807217,1461610514,1460797456,192544792,973112736,1179691057,1077487360,973088098,1178881073,1074448130,1494783074,1493965984,192413752],
  [654311444,302148788,478744769,1261730902,474782017,1480745492,155354561,572992548,1361844900,186517079,654311456,572992578,302148695,1228407894,1394637570,1361844994,302148736,1265162809,1359483044,1261731072,303169875,1231297081,303169619,654311456,1265162809,478744736,303169875,474781984,1484178464,155354528,654311444,572992578,303169592,1231297081,1399870080,1360012034,303169560,572992548,1359483044,187045944,302148788,1228407894,302148660,1261730902,1361844900,1265162774],
  [1796751394,192458870,192459830,1077821543,1074675815,965755269,1807950406,976694549,973548821,235283861,184977313,578292776,578294808,192460096,1087841088,1111389316,1108243588,192459008,578294822,578292758,192453952,1084695360,1111387268,1108241540,192452864,1077821543,578292776,1121385216,578294822,1118239488,184974951,184977028,1074675815,578294808,1121383168,578292758,1118237440,184950375,184952452,1796751394,1087841088,973573282,1084695360,973548706,965754930,235283634,1807950406,184977313,184975233,192458870],
  [889199074,892344786,907811170,895490482,907549026,910694738,817152370,992221410,54401522,51255794,914651234,50469362,911505506,908359762,820303986,991435106,54270450,51124722,913864802,50338290,910719074,907573330,817158258,872440178,792510930,789365218,794876322,788578786,791730626,788584898,50362690,889223648,892369360,907835744,895515056,907573600,910719312,817158512,992245984,54426096,51280368,914626656,50493936,911480928,908335184,820297840,991459680,54295024,51149296,913840224,50362864,910694496,907548752,817152112,872415600,792517072,789371360,794870176,788584928,791724480,788578752,50338112,1516634211,1517420641,67502197,1514274913,68288627,71434353,71434289,889199074,889223648,71434356,1516634211,994181202,994205776,71434340,892344786,892369360,68288628,1517420641,991035490,991060064,68288596,895490482,895515056,67502196,1514274913,990249058,990273632,67502132,992221410,992245984,67240052,991435106,991459680,67108980],
  [339482681,336336953,1266753586,1551368246,1228151106,1225005378,1325406466,1078378673,1262016565,1258870837,1325973570,1258864738,1311949058,1308803330,858059106,1077225077,339482882,336337154,251664706,944666801,302039330,302307602,152629602,1308809314,192445202,192420642,151843170,1224767522,154990898,151845170,33616242,1227913664,1224767936,1325693248,1258871008,1333301536,1333563664,858061280,336337184,192445328,192420768,151845344,251664688,154988976,151843248,33616368,1125683552,1516372022,990013600,205389911,202244183,998113329,339482681,1227913664,1266753587,205389911,1300402227,944666960,944666944,336336953,1224767936,1266753585,202244183,1300271153,941521248,941521216,1551368246,1258871008,1258870944,1125683552,1179684913,1292507296,1077225216,1078378673,1516372022,202244134,1077225077,336337184,336336928],
  [268828869,255983857,255983841,1229324513,911511668,1329488033,872554898,1229062369,910725236,1329356961,872423826,1261469857,1093697554,1040226324,872448274,1090552224,1229193425,872579504,1228931281,872448432,1160781969,872423728,336154679,1157667216,895498642,1045504113,1045504049,1042364464,910725392,336130103,1157661072,895492498,1045479601,1045479473,1042339888,910719248,268828869,1090552224,252838099,336154679,1337391251,1261476224,1337675814,336130103,1337415763,1261470080,1337651236,1195139456,1195401472,255983664,255983648,255983857,1157667216,1337413793,1157661072,1337389153,1225810192,252837937,1045504113,1045479601,268828688,1229324513,1229193425,336154644,1229062369,1228931281,335892500]
]
set_option maxRecDepth 20000 in
private lemma chk9 : checkChunk 136 chunk9 = true := by decide +kernel
private lemma len9 : chunk9.length = 10 := by decide +kernel
private def chunk10 : List (List ℕ) := [
  [1879048262,202930278,67139702,1034076278,1033289846,1325402308,1033027702,1326188708,1329334420,817176820,1090521316,1261449412,1258303684,1096818820,1258305700,1093673092,1090527364,817178740,1034051702,1033265270,1325408450,1033003126,1326194850,1329340562,817178866,1090527458,1261451458,1258305730,1096812674,1258303650,1093666946,1090521218,817176690,1081737443,1081999585,209221888,1078853857,206076160,202930432,67139968,1034076278,1034051702,186185443,1081737443,1312823492,1312817346,186187363,1033289846,1033265270,186187489,1081999585,1309677764,1309671618,186185313,1033027702,1033003126,186162913,1078853857,1308891300,1308885154,186160737,1879048262,1090521316,872548596,1090527458,872554738,1090527330,872554610,202930278],
  [1112291666,907987314,1233973298,907725170,1230827602,196769969,196769953,1023447268,947558515,219214178,907730997,218427746,907993139,218429762,907731010,1112316240,907993456,1233973296,907731312,1230827600,196745393,196745361,1023422692,947533939,219216224,907724853,218429792,907986995,218427712,907724864,202244295,201457863,1125673280,1080762483,202244230,201457798,67240086,899711344,201457860,67240164,1112291666,1112316240,1095049412,899711344,196745330,196769904,196769888,907987314,907993456,907993424,202244295,941498722,941523296,941523264,907725170,907731312,907731248,201457863,941236578,941261152,941261088,1080762483,201457860,201457732,1023447268,1023422692,1076961476],
  [1660950610,1163919697,1163919681,1160773969,1160773953,956301425,956301409,1073743697,889203315,1040195169,889203299,1040189025,889197157,238956913,238956897,1073742673,889201267,1040194145,889201251,1040188001,889195109,238825841,238825825,872416113,872416097,795638225,795638209,792492497,792492481,20740593,20740577,1163920208,1130371920,923149429,1130365744,923935859,889198993,823709040,1160774480,1127226192,923143285,1127220016,923929715,889192849,823684464,1073743184,1073742160,1660950610,1163920208,1163920192,1160774480,1160774464,956301424,956301408,1073743184,889202802,1040194656,889202786,1040188512,889196644,238831984,238831968,1073742160,889200754,1040193632,889200738,1040187488,889194596,238825840,238825824,872415600,872415584,792517072,792517056,792492496,792492480,20740592,20740576,1163919697,1130371920,923929716,1127226192,923935858,889199504,828780913,1160773969,1130365744,923143284,1127220016,923149426,889193360,825635185,1073743697,1073742673],
  [454033507,910164433,910164417,1177819473,1177819457,910694817,1127222852,1177551153,1177551137,909902273,1130366594,1375731809,1376174098,777681393,777681377,993788353,1258291809,104858097,104858081,1046481457,1046481426,941152545,823708850,1043333713,1043333652,940341569,822897780,167803153,167803926,50362769,50362753,1164706704,1612185700,823715312,1130365744,923935859,889198993,823709040,1161562960,1611405474,822904304,1127222064,924716147,889454993,822898096,167804368,167803344,454033507,1164706704,1164706688,1161562960,1161562944,1258291984,1258291968,167804368,219284595,941153632,889202850,940342688,889458788,774932976,774932960,167803344,219283571,941152608,889200802,940341664,889456740,774930928,774930912,50362864,50362848,910694496,910956576,909901984,910164000,104857904,104857888,910164433,1612185700,907811217,1611405474,907018641,454033424,219283729,1177819473,1127222064,793772529,1177551153,1130365744,792992241,993788353],
  [1073882803,1073776433,980960434,1895825540,1167328419,1168113953,470030530,1896087620,1164182691,1164968225,469768386,1443627714,859362546,856214770,420006114,201329860,1225679554,1225523906,242838770,1295936049,1295936018,1295780386,863515362,1295934001,1295933970,1295778338,863509218,1228669474,864582322,863771314,242840626,1295934352,1295778720,242841072,1144785856,1292790544,1292634912,863777760,1144783808,1292788496,1292632864,863771616,469768368,423153904,420006128,242838832,1896087680,1895825472,201329920,1509953732,1513097412,1073882803,1295934352,1500530848,1513097412,172621941,1044381888,172884053,1073776433,1295778720,1499738256,1509953732,169477237,1041237184,169739349,1895825540,1144785856,1144785792,1896087680,172884273,1375734432,172622097,1896087620,1144783808,1144783680,1895825472,172097841,1375732320,171835665,201329860],
  [1045485985,944136673,973521202,943874529,973527218,1181752082,788595122,1191192291,1337938273,503709764,222691809,222691777,1478762593,438579300,222429665,222429633,1477976161,437792868,1359897281,1449397824,437008436,805322868,1360159634,188875233,188875169,503709746,1359219490,437793074,805323186,1459886386,1346576737,1346601057,1066410290,1191192291,1360159634,1228303957,1459886386,1228041813,185730275,1346600998,1066410290,1337806947,185729251,1337937954,1343430755,188874804,222429458,222429442,1337938273,188875233,1337807137,1346576737,1059242273,897606081,185729345,1045485985,503709746,1228041889,944136673,222691809,944005569,943874529,222429665,943743425],
  [1160783539,1164968353,469770450,1044382113,1177826917,1333539105,858060018,339507489,1160782499,1312555681,151844082,1228825249,1228931618,922784964,151846066,1229087568,1228931920,1232875793,944642481,944642449,1478244912,152632688,1145045840,1482688096,1460673072,151846256,1227888913,469770288,922891460,151844144,1179398449,172097969,922785120,1896087620,1299984689,1299990577,1074079349,1160783539,1229087568,1229087552,1896087620,1164182691,1500530736,1500530720,1074079349,1227888834,339507456,1299984422,1299722291,171835495,1044381760,172097668,1164968353,1228931920,1499738257,1299984689,1376524434,1160782608,1040197138,1044382113,944642481,1145047824,1179398449,973084850,1177826064,1177826832,1145045840,172097969,171835793,339507489],
  [503322818,1160789683,470032594,1160783539,469770450,1177826917,858060018,1225941714,1326187154,1160788643,152630514,1160782499,151844082,1228931618,151846066,1229087680,1228932032,1329333120,1145048000,1326189344,1478245024,152632800,1145045952,1326187296,1478238816,151846368,503322656,469770400,1358962816,151844256,1662779555,1661993123,1027617057,1073882803,1560284356,1183849525,1073751731,1229087680,1073882803,1500530848,1073751731,1316954272,172621941,172884053,503322818,1228932032,1073882678,1560284356,1377722421,1160782720,1090528786,1160789683,1145048000,1359224994,1662779555,172884385,1177826176,172622209,1160783539,1145045952,1358962786,1661993123,172097953,1177819968,171835777,1225941714],
  [1359225186,1286814001,470032722,1314453809,1295267429,1482688274,858060146,944667057,944667041,1481390642,152630642,1227913505,469794866,922916036,151846194,1358987680,1283662129,469795216,1314713905,1292115543,1483476752,858062256,943856049,943856017,1478238768,151846320,1228151057,470032432,923153604,152630576,1179685169,1178874161,922916256,1895956612,1350508849,1350533169,1551368246,1359225186,1358987680,1308898917,1895956612,1476401442,1476688160,629237811,1551368246,1228151106,1227913600,1286813728,1350246451,914358435,914489491,109052083,1286814001,1283662129,629237937,1350508849,914489761,914358673,109052337,1314713905,1179685169,1295267472,1314453809,1178874161,1292115538,944667057,943856049,943724961],
  [1761788066,201358390,201360406,1912602660,1912608788,1180972645,1177826932,1459618468,1460406932,1180972612,1177820852,1459620452,1460404820,1180966532,889459428,824888563,890245828,824888531,1912608802,1912602642,1177826917,1180972658,1460404898,1459620498,1177826882,1180966578,1460406882,1459618386,1177820802,890245858,824863987,889459394,824863923,201360672,1027760577,201358592,1091567843,1912602660,1912608802,957350115,201360672,1731380354,1731355780,242895091,1091567843,1333278819,1333276771,242888947,873595123,1027784742,1027760166,243150963,1761788066,1912608788,1342183745,1912602642,1342177569,1333276993,243151329,1027760577,876741089,1130378853,824863988,1127233125,824888562,957349985,242889057,1177826932,1180972658,1180972594,1177820852,1180966578,1180966450,201358390]
]
set_option maxRecDepth 20000 in
private lemma chk10 : checkChunk 146 chunk10 = true := by decide +kernel
private lemma len10 : chunk10.length = 10 := by decide +kernel
private def chunk11 : List (List ℕ) := [
  [1224920787,1224740565,1224920771,1224746707,1224896197,255983953,255983937,1140862675,1074923394,1232470337,470311109,1229324609,471097539,1232620162,868829300,1140860627,1074922370,1232208193,470048965,1229062465,470835395,1232614146,865683572,1090544742,956328036,1264615448,861970548,1261469720,858824820,956334100,858825812,1299729344,1299723200,1040196704,956334560,1414011840,861971952,1414005664,858826224,956328336,858825168,1449928608,1449922496,1090545024,1261470144,1224920787,956334560,1795162880,1261470144,1211922816,255983728,255983712,1224740565,1414011840,1176261175,1449928608,1449928576,470835536,1224746560,1224746707,1414005664,1176259127,1449922496,1449922432,470049072,1224740384,1140862675,1299729344,1232620128,1140860627,1299723200,1232613984],
  [1245458147,202931302,201360454,1180880611,1299993207,1499619415,1299991159,1496473687,1180706499,865677556,1147152099,956303588,1299993175,861946100,1299991127,858800372,956309652,858801364,1177734883,1296847479,1499643959,1296845431,1496498231,1177560739,865678578,1144006371,956309730,1296847415,861947122,1296845367,858801394,956303506,858800338,202147200,201360768,202931456,1081737443,1180880611,1177734883,1801454210,1081737443,1312823492,1312817346,186187363,1299993207,1296847479,186187617,202147200,1144006308,1147152034,1075708998,1299991159,1296845431,186163041,201360768,1144000196,1147145922,1075446822,1245458147,1147152099,1496498260,1144006371,1496473682,1090520166,876716897,202931302],
  [1081190241,1078019937,168985827,1818962019,1427386596,1316981335,1426600164,1316979287,1232882263,868823284,1147152099,956303588,1299993175,861946100,1299991127,858800372,956309652,858801364,1818697827,1427126626,1313811001,1426340194,1313808953,1229730361,865678706,1144008419,956309858,1296841273,861947250,1296839225,858801522,956303634,858800466,1896904960,1896118528,1354473569,1555331174,1818962019,1818697827,1245482368,1555331174,948748515,947937507,948068547,1427386596,1427126626,1179406935,1896904960,948879713,948068705,168985984,1426600164,1426340194,1179404887,1896118528,945733985,944922977,168199552,1081190241,1144008419,1232882274,1078019937,1147152099,1229730404],
  [1232077249,1228931521,1329332609,1245714849,1499463841,1496318113,239206881,1080378273,941433972,941171828,1236021780,873546721,1080066072,1076920344,238859489,1249643456,1660958804,889208948,1236022112,454033510,218500309,453247078,219286739,453249094,219286675,1232876384,454035556,218498261,453249124,219284691,453247044,219284563,1076920768,1249643456,1236022112,1496320192,1232876384,1496318144,1333277504,238859744,1076920768,872448480,946211027,1083523840,946208979,1080378112,1228931136,239206624,1232077249,454033510,219284598,454035556,219286644,454035524,219286612,1228931521,453247078,218498166,453249124,218500212,453249060,218500148,1245714849,1660958804,890251987,1080378273],
  [1489589362,1295269603,1496500498,1110720227,1145870625,1152129826,1177584658,1308901091,1107330496,1478893733,1849917601,1275072149,1361844326,1489589312,1073800640,1496500416,947003809,947003777,222437793,222437761,910965025,910964760,1459894610,1144264373,1299467425,1409294690,1360011618,1477187906,1360161618,186516707,1360009506,186516579,910965106,1308901091,1409294690,1347387494,910965106,910965090,222437714,222437698,1107330496,1459894610,186516598,1360011618,1360011586,1308900914,186516566,1489589362,1849917601,1489589298,1360161618,944923041,223478177,944791937,1295269603,1144264373,1295410849,1110720227,1073800640,1073800384],
  [306315745,573757633,1489304737,1229928801,1485872321,167834962,909934977,1108272544,1163733345,187047030,1145053601,1360011971,1177827713,167835008,1107330464,1282851233,1444712736,487063638,487065670,910584257,218762405,1177828690,1330854241,1231034937,487065748,487063684,1057382721,187046994,335595577,1108272544,1107330464,1478363331,1177828690,1489304736,573757568,1499294786,335595577,303169747,1326891155,914895012,909935008,944113812,222586967,306315296,306315745,1282851233,941778038,1330854241,1326891329,1478363233,303169825,1163733345,487065748,218762420,573757633,487063638,222587329,1229928801,1145053601,335595544],
  [1178621667,186185074,1177740370,1275078371,1110123748,1486568548,1109861604,1486437476,1236027991,186184761,1090522340,1082000256,1360183398,1115629592,1359396966,1112483864,1359398982,186184960,1489720434,1489589362,1486437458,1144270563,1452287778,1452281666,1090522370,1818697827,1360185698,1477886050,1359399266,1477099618,1359397186,186178617,1112484178,1275078371,1818697827,1245482368,1112484178,1084334679,947937507,948068547,1110123748,1489720434,1489720402,1360185698,948879777,948068769,947937665,1109861604,1489589362,1489589298,1359399266,945734049,944923041,944791937,1178621667,1144270563,1236028002,186185074,1090522340,186184818],
  [1311977075,1464347986,1501319442,1467493682,1498173714,196770097,196770081,186174834,1498198098,1315715858,1467518018,1315713810,1464372258,438362210,186180866,1308831347,1464372560,1501344016,1467518256,1498198288,196745521,196745489,186180976,1498173520,1314929424,1467493440,1314927376,1464347680,438356064,186174720,202245319,201458887,1208561203,1241785971,202245254,201458822,877076785,201458884,899711344,1311977075,1308831347,1800372292,899711344,196745330,196769904,196769888,1464347986,1464372560,1075102919,202245319,1149264161,1149239569,1311976976,1467493682,1467518256,1074316487,201458887,1146118433,1146093841,1311974928,1241785971,201458884,201458756,186174834,186180976,186180720],
  [1325416051,1746061602,1261444807,1745275202,1261438663,196770193,196770177,1077757841,1397672531,219215202,1477476420,218428770,1476689956,436508868,806920420,1360978272,1360716128,196745617,1198535520,941237365,941499507,218428736,1225012853,1225014899,1225014835,1933517840,437295456,436509024,806920560,1308831347,1158426227,1164493875,1112316240,1325416051,1308831347,1800372292,1112316240,1095049412,196769904,196769888,1746061602,1360978272,1164493974,1225012853,941499746,1325415984,913842745,1745275202,1360716128,1161348246,1225014899,941237602,1325413968,913836601,1933517840,1158426227,1261438544,1077757841,1198535520,913842803],
  [1325676149,1109146978,1479317589,1178244308,573579522,1361481924,1489173570,1177588948,573603906,947820881,947820865,486570118,944668993,911139089,911138840,1427325280,573604112,1489171536,573579344,947796305,944644433,911132945,1308831411,1224752819,1309091381,1359780192,1497722960,1159206453,1177588992,1224750709,486570304,1040761909,911139184,1325676149,1308831411,1242070727,911139184,911139168,944669008,944668992,1109146978,1427325280,1234104593,1224750709,1362117205,1181499168,1291861636,1178244308,573604112,1496928404,1224752819,941243746,1325676112,913992249,1359780192,486570304,1291847219,1177588948,573579344,913992309]
]
set_option maxRecDepth 20000 in
private lemma chk11 : checkChunk 156 chunk11 = true := by decide +kernel
private lemma len11 : chunk11.length = 10 := by decide +kernel
private def chunk12 : List (List ℕ) := [
  [1110719826,1293175988,1480745153,1487713905,1495864403,1261725332,1495864356,508072017,508071956,474781809,474781793,440434897,440434881,155354353,155354337,1490091184,1379066256,1493647648,1047552912,1141907731,977809617,1174682656,508072208,1495864496,973901216,1313647280,1293162771,973894960,1293175840,1464631600,1379797808,1293985875,1160306864,1110719826,1490091184,303169875,508072208,508072192,474782000,474781984,1464631600,1447041298,1484047520,1484178464,192545107,440435072,155354544,155354528,1293175988,1495864496,1495864464,1160306864,1160306832,1310070928,192544961,1379066256,1379797808,1593970212,1487713905,1313647280,1313647152,508072017,1047552912,1209326241],
  [1930167330,1495028850,974050530,1162642033,1265656418,1299317298,1081238146,1744989380,1930167312,1299317536,1486134897,1495028787,1265656592,1495028768,490651809,490651670,443558113,443558081,440715441,440715409,155634929,155634897,1486896242,1378885842,1159465251,1041262290,168170725,1644720198,168170661,490651794,1044382945,1044382817,1159471218,1930167330,1744989380,1298555155,1486896242,1264845091,1500717104,1500717088,490651794,440715474,490651778,440715458,443558066,155634930,443558050,155634914,1495028850,1930167312,981364945,1159471218,1298554929,1264844881,1080426518,1486134897,1378885842,1162636048,1044382945,168170708,1644720260,168170644,490651809,1041262290,1041262162,1162642033],
  [1112223058,1477218017,190092468,1157921910,1363974849,167838034,167839042,1111418256,1481156305,190192758,1157641396,1360036545,167839120,167838080,1748252994,1293985910,1308923557,1363568849,1293162883,1479674017,190092432,1748009344,1293175988,1311800919,1364328673,1293979971,1479958609,190192722,306315505,1112223058,1111418256,303169987,1748252994,1235259961,1364328534,1402255938,1748009344,1363568788,1231321657,1399894656,192545219,1363974912,1360036610,306315304,1293985910,1293175988,1495864464,306315505,1160587346,1160306832,192544961,1481156305,1364328673,1308923444,1477218017,1363568849,1311800886,1157921910,1157641396,1231321761],
  [1295269202,1292123474,1480745281,574544977,574544916,478744689,478744673,1929404434,1298799426,1265156882,1494785090,440435025,440435009,155354481,155354465,1929404672,1494785328,973268384,1317598000,1265156896,973262000,1292123168,574545040,1464756561,1494726816,1912784400,1312456352,1460540689,896010296,1159235888,1464631600,1382820528,896010420,1295269202,1929404672,1265162809,574545040,574545024,478744752,478744736,1464631600,1447041298,1484047520,1484178464,192545107,440435072,155354544,155354528,1292123474,1464756561,1496304722,1382820528,1483392049,1460797521,192545089,1494785328,1159235888,992352312,574544977,1912784400,1334121009,1929404434,1317598000,1259657825],
  [1275077986,1845680228,1180242006,1845524578,1179430998,172131729,172131713,1819850000,1816698128,1283555927,487770403,487770152,486985798,218169728,1820660880,1817509008,1280385593,488008003,488007720,487223366,218276224,1849106533,486986050,906416482,1852276835,487770402,907200866,1275077986,1849106533,1180242519,1852276835,1179431511,172131728,172131712,1819850000,1820660880,1283555414,487770402,487770370,488007812,226492801,1816698128,1817509008,1280385080,486986050,486985986,487223428,223348097,1845680228,488008003,906416995,1845524578,487770403,907201379],
  [1288792292,1317787537,1317787521,1309450468,1182203777,1498178945,1284813860,1317527441,1174421732,907987064,1284814160,1311600483,1311600419,1312771408,1176571683,1495880995,1288792080,1311341411,1177742672,911874168,1313031504,1310102756,304118101,1815911696,1364603076,1360716096,304117845,1288792292,1311341411,1179624768,1313031504,1313031488,1498178880,1275676228,1317527441,1284814160,1177274564,1310102756,1495880900,1310102724,1283558976,1317787537,1311600483,304117880,1815911696,1366842147,1358996353,304117816,1312771408,1177742672,906654549,1309450468,1174421732,914492245],
  [2013265956,2016411668,1066410098,1526990964,1161568434,1158422706,1258297506,201330293,1294991474,1291845746,1308622946,202114754,1292001331,1295147057,1292001314,285212740,339476530,336330802,336355362,202113730,994605110,991459382,1081156162,201329253,168589491,171735217,171735201,205259330,791736562,788590834,788592866,339501360,336355632,336331040,205259712,1311768752,1308623024,1291845792,2030043200,996959168,996934592,1046487088,202113856,791738864,788593136,788591072,1580228944,1577083232,1516240950,285212928,925929936,922784224,989882656,1513097332,1509951604,991459680,2013265956,339501360,339501344,1580228944,1180965043,1312829552,1299198099,1513097332,1298411635,171735472,171735456,926710224,926710208,792756720,792756704,2016411668,336355632,336355600,1577083232,1181751473,1309683824,1298411665,1509951604,1299198065,168589744,168589712,923564512,923564480,789610992,789610960,1526990964,205259712,205259648,285212928,201328183,201329536,201330304,201330293,2030043200,201328213,285212740],
  [1026738418,1023592690,1879048262,285243462,201357414,201359446,67139702,2100297796,2097152068,997783856,1598210225,1159471331,1162617057,1162617025,202116837,1295786100,1292640372,1175199844,202901188,167915748,167917780,50475252,2100303938,2097158210,997759280,1598185681,1159465187,1162610913,1162610849,201330405,1295779954,1292634226,1175193698,202901186,167917794,167915730,50475250,1080426739,1081213169,202146080,285243648,201359648,201357584,67139888,1026738418,2100297796,1264851171,2100303938,1264845027,1232806003,1233068131,1080426739,1097072867,1162610804,1299365971,1162616946,1299341363,1265631315,1081212966,1023592690,2097152068,1265637601,2097158210,1265631457,1233068145,1232805985,1081213169,1097859297,1159465076,1298579537,1159471218,1298554929,1264844881,1080426518,1598210225,1598185681,202901095,285243648,201330372,202116802,202116738,202116837,201330405,201328325,285243462],
  [520093730,1695554226,503316530,1629225187,1560284866,486957217,1228300577,1628438755,1560282818,486695073,1228038433,1627939011,890245858,828006897,828006881,285212696,1560281794,268460321,1228038817,927490513,927490497,942956961,1027617346,926704081,926704065,942694817,1027611266,925917633,58327794,825254369,58589906,1695553715,520093712,503316528,927859185,927859153,1612185795,1024471872,927072753,927072721,1611399363,1024465792,1610612931,58590192,890241936,58328016,1629225698,922787312,922785248,1628439266,922781168,922779104,285212928,520093730,1695553715,503316531,1629225698,1560284355,486697120,1228301088,1628439266,1560282307,486695072,1228038944,1627939522,890245347,825275888,825275872,285212928,1560281283,268460320,1228038304,925929936,925929920,942696864,1027616804,925923792,925923776,942694816,1027610662,925917632,58327283,825254368,58589395,1695554226,520093712,503316529,922787312,922787280,1610625218,1024471361,922781168,922781136,1610619074,1024465281,1610612930,58589681,890241425,58327505,1629225187,927859185,927597025,1628438755,927072753,926810593,285212696],
  [2264924178,1127229171,1312829793,1660953315,1147406034,1180966578,973521010,2013266498,339501345,1180965554,1299198610,1298412146,171735457,926710209,788594930,2264924192,520093764,1148191680,454033635,1360003283,453249124,973521120,1560284789,1299198816,452986980,1180965696,452991171,927078849,452993060,788595168,1127228658,452993250,1661993123,520093730,1560284355,452987042,1027617057,1660952802,1560284276,889202930,2013265956,2264924192,1127228658,1312830304,1660952802,1147405523,1180966067,977170656,2013265956,339501344,1180965043,1299198099,1298411635,171735456,926710208,792756704,2264924178,520093764,1148191169,452993250,1360003794,452993218,980959457,1560284276,1299198305,453247077,1180965185,452991170,923567552,454033474,796918241,1127229171,454033635,1661993634,520093730,1560284866,453247139,1027617568,1660953315,1560284789,889203443,2013266498]
]
set_option maxRecDepth 20000 in
private lemma chk12 : checkChunk 166 chunk12 = true := by decide +kernel
private lemma len12 : chunk12.length = 10 := by decide +kernel
private def chunk13 : List (List ℕ) := [
  [520486980,1337938289,1337938273,1045479857,1045479841,1337258337,1228148308,1313116529,487196756,1325556017,1325556001,1312323937,940207220,156924401,156924385,1312854385,486934612,1325424945,1325424929,1312061793,939945076,156137969,156137953,1261461857,1298412306,1258322209,1158447128,439388369,439388353,858814945,858819809,1450184656,2248278052,973527408,2248146980,973521136,1130627888,788595184,1396710320,1862271249,1395923856,520486928,486934800,1610625410,939945296,1379664816,2164260880,1040219536,1158447536,520486980,1450184656,1450184640,1396710320,1127228818,1413219232,1225158229,1379664816,1379664800,1449922496,1224896085,439388624,185730259,858820080,858820064,1158447536,268828757,1258322336,1261468032,1337260144,185729235,1337258080,1337937952,991035603,1343430739,1093689728,1112463616,809271792,809271776,156137840,156137824,1337938289,1862271249,1337807153,2164260880,1059242289,1611405698,185729361,1045479857,520486928,268828945,1313116529,2248278052,1309690481,1312854385,2248146980,1309684337],
  [1078854113,1078067681,1761788066,318797848,202931254,202144822,201360406,2264924292,1074563041,503316676,2265192468,1359375060,1359219412,437792996,2264930324,1359373012,1359217364,437006564,503322676,1360003748,437008564,805322996,2264930434,1073776609,503322818,2265186322,1360161490,1360005842,437795042,2264924178,1360159442,1360003794,437008610,503316530,1359217314,437006514,805322994,201360832,2033984256,202145152,318798080,2264924292,2264930434,1090528995,201360832,1180855925,1177710197,1246002048,318798080,993059264,993034688,186160757,205289856,1181751460,1181745314,1078067328,1074563041,1073776609,1249642945,2033984256,1249386849,1249380705,889209461,1078854113,2265192468,1144262356,2265186322,1147408082,1660957379,186160993,1078067681,2264930324,1144260308,2264924178,1147406034,1660951235,186154849,318797848],
  [536870946,1747985618,576722994,1598185809,1375914210,1262485857,1496787026,993821553,1046741730,940373234,1296220769,1182282354,1598186004,1165757010,940375202,1746034899,536870928,576722992,1074087280,1165757280,1132213088,1182282560,1896874549,1047528288,940375408,168174773,1115429680,1647585350,1375914064,168174741,1598186320,1074087793,1074087729,1645218019,168955123,1245446449,168955059,1896874036,1644437730,1296844913,993821040,536870946,1746034899,576722995,1598186320,1375914723,1262486368,1501318227,993821040,1046741219,947525875,1296220256,1182281843,1598185536,1165756499,947787939,1747985618,536870928,576722993,1074087793,1165756769,1129069408,1182282049,1896874036,1047527777,947788145,168955060,1115429169,1645504644,1375914577,168955028,1598185809,1074087280,1074087216,1644437730,168174834,1245446960,168174770,1896874549,1645218019,1296845424,993821553],
  [1913389842,1107574130,1426340194,1747985746,1489302642,1163452721,1163452705,536895506,576747570,1131950946,1182544706,940373362,168199349,1375920210,168199333,536895744,1751311760,576747792,1593845475,1375920576,1279418705,1489302672,1913389617,1047528384,940375504,947003729,222437745,222437713,910172465,910172433,1897029827,1694532032,1897029670,1677736290,1664618661,1299454257,1299467313,1896743060,1664362834,1347387505,1866733650,1913389842,536895744,1299467444,1897029827,1409294690,574038069,1347387494,1866733650,910172530,272373817,910172514,1129093456,222437714,223346869,222437698,1751311760,1694532032,1501653105,1896743060,1382820560,1115715889,1593845314,1107574130,1593845475,574038113,1664362834,944922993,223478129,223347041,1747985746,1677736290,939670898,536895506,1913389617,272374049],
  [2352880774,1897316518,1316721365,1896530118,1316722387,1232620247,1316722371,1896399046,1316720339,1232621269,1316720323,1232623315,1316718277,1232623299,851536116,1950394449,1798334660,1299733205,981158068,1299734227,978012372,1299734211,983518292,1299732179,977225940,1299732163,980372628,1299730117,977226900,841301236,841303268,1509959910,1713696992,2283219072,981159344,2282432640,978013648,1369987808,983517520,2282301504,977227216,1369985760,980371856,1369983712,977226128,841303536,841301472,1897971861,1898102931,202908729,1897316499,202122297,201335865,1509959938,2068236416,2352880774,1713696992,1801175232,2068236416,1080410835,876773872,876773856,1897316518,2283219072,1176263381,1897971861,1080411985,1299732384,1232623296,1896530118,2282432640,1176264403,1898102931,1080405841,1299730368,1232621216,1896399046,2282301504,1176262355,1897316499,1080403793,1299729344,1232620128,1950394449,1509959910,201336006],
  [587202628,1194362833,503737444,2268226582,503475300,1363435969,1069582390,2268095510,503344228,1363173825,1066436662,996541378,1046513718,1363174209,1191216164,1191217105,1802707792,1099006672,1802732240,1098982224,1031936960,923936195,1194362320,1191216592,1207994257,587202576,506490128,503344400,1191210368,2268095744,1802707281,336462903,2268094720,1802731729,336461879,587202628,1194362320,506858597,2268095744,506856549,1363436480,1069582903,2268094720,506855525,1363174336,1066437175,996540867,1046514231,1363173696,1194362432,1191216592,1802707281,1099006161,1802731729,1098981713,1031936449,923936194,1194362833,1191217105,1207993744,587202576,506880273,506855697,1191210881,2268226582,1802707792,336462902,2268095510,1802732240,336331830],
  [503326146,1228154322,1261477793,1227892178,1261471649,1195161505,968949970,1831887058,251667922,1337392018,1224770615,1337416530,1225032757,506496018,251692306,506496448,1225033184,1258307475,1224771040,1258301331,1191991187,968949984,1828716768,251692512,1337652128,1227891767,1337676640,1228153909,503325728,251667744,268569719,268831861,268831797,2201776260,2198605956,1543508164,2201774212,2198603908,1543506116,506496448,2201776260,1937736736,2201774212,1937712160,1564634308,1261471392,503326146,2198605956,1937474578,2198603908,1937450002,1561464004,1258301074,1228154322,1225033184,268831940,268569719,1042366290,1045505888,268831876,1227892178,1224771040,268569796,268831861,1042341778,1045481376,268569668,1831887058,1828716768,268438724],
  [1245458291,1245482865,1245482849,285244486,205291576,202145848,202146856,543163428,543169556,511199284,1241517300,1376527203,1376551777,973081828,202247909,1382207603,1382994033,1382994001,202247877,976233588,973087860,1075234436,543169570,543163410,511199282,1241523442,1375740771,1375765345,973087970,201461477,1382183027,1382969457,1382969393,201461413,976227442,973081714,1074448002,285244672,205292848,202147120,202146080,1245458291,543163428,1382969524,543169570,1382994098,511199331,981102931,205292848,205292832,1375765108,981389427,1376551538,981364851,1376551522,1081212968,1245482865,543169556,1382183092,543163410,1382207666,511199329,981365073,202147120,202147088,1375740532,981127281,1376526962,981102705,1376526930,1080426520,1241517300,1241523442,1241523378,285244672,201461444,202247874,202247810,202247909,201461477,201459397,285244486],
  [1278223730,1178646385,1178646369,1111531377,575177810,939590002,221316434,671377476,1275103089,1309978341,2368870420,575178000,654886993,1485330580,2288805504,1195134164,1360192353,946675088,1363331377,221316496,939591056,939590016,2368870466,671377426,575349842,1144295281,1362000722,1313098865,1313098801,1175475570,1141124466,1175474482,2287993894,1108360562,336631865,1278223730,671377476,1313098964,2368870466,654887010,577184035,1479181122,2287993894,1363331410,1192013541,948748707,1360192306,947937699,226492835,948068739,1275103089,1175475570,1175475538,1108360562,577183841,948068721,226492769,2368870420,671377426,575349857,1141124466,1365121377,1309978226,1309978162,1178646385,1144295281,1178645297,1111531377,2288805504,336631864],
  [1325409714,1870696504,1817951393,1836622002,1203589938,1237250866,943883681,2373626918,2373889046,515205205,671876134,1334024310,1333893238,1236601431,537921576,1109340067,1109346209,1237250944,503323750,506471494,503325766,1325409344,1066419634,1046496690,1066418482,675021954,671876226,1445524274,503326114,506469762,503324034,1269923890,541067522,537921794,276336697,2373626918,675021954,1292029859,541067522,1752210816,490997863,906267255,2373889046,671876226,1292036001,537921794,1751424384,487852135,906242679,1325409714,1066419634,515205170,503326114,1161602977,1790197810,1337551522,1870696504,671876134,1325974646,1046496690,1236601522,490998145,906267553,1836622002,537921576,276336696]
]
set_option maxRecDepth 20000 in
private lemma chk13 : checkChunk 176 chunk13 = true := by decide +kernel
private lemma len13 : chunk13.length = 10 := by decide +kernel
private def chunk14 : List (List ℕ) := [
  [1282751732,1311232244,1317787361,1182203633,1165021027,1162644689,1228709012,1279599860,1311492340,1317527249,1181392625,1164210005,1165765857,1231830164,537052294,1278828273,1312243541,1275676401,1309103971,1226356048,1309103907,1342392049,272499862,1419700849,1493784853,1418889841,1494569251,625299633,1282751504,1346315508,537052180,272499860,1175885044,1175074036,1175072980,1282751732,1279599860,1232670563,537052294,1316171058,1313031504,1313031488,1346315508,1420718196,1419907188,625299684,272499911,1501300002,1498178880,1275676228,1311492340,1278828273,1310696784,1175885044,1159255732,1158710608,1224799937,1311232244,1275676401,1310428466,1175074036,1162376916,1157899570,1227921089,1342392049,537052180,272499905,1182203633,1181392625,1181391585],
  [1346611169,2127774230,272401793,1920477238,1059276769,1059276737,1930445876,1096827060,1229114785,1090536612,1917325398,1059151841,1059151777,1929658450,1093682386,1232235969,1090535618,2127774464,1920477345,1306331767,1917325505,1305520759,579881057,1292005463,2124628736,1920475425,1303186039,1917323585,1302375031,579874913,1292003415,1920477238,1917325398,579881062,2127774464,1306595959,1305784951,1455982183,2124628736,1303450231,1302639223,1452836455,272401792,1229114562,1232235684,1346610816,1059151841,1920477345,1460992929,1920475425,1460730785,1225968850,889209765,1059276769,1917325505,1460181953,1917323585,1459919809,1225157812,889209795,1346611169,1930445876,1292816502,1929658450,1292005494,1258309750,1346610049,2127774230],
  [352355346,352355584,1354483681,1299941558,1351331809,1296797908,1293652180,1301114755,1350543329,1295986900,1292841172,1300303747,1292030134,1293102371,624951745,1350059028,1350059250,1293653234,1297971105,1292842226,1297160097,1296246113,1350058034,1346907378,1293913330,1297710945,1292031218,1296349025,1299367329,1346906194,1346118898,1293102322,1296899809,1292291314,1296088801,1302512033,1346117778,352355584,1350059250,1300201654,1346907378,1297056980,1297709987,1297056964,1346118898,1296245972,1296898979,1296245956,1296087909,1297159828,624951522,1350542978,1354483681,1293913330,1293913298,1293102322,1293102290,1300303538,1354482273,1351331809,1293653234,1293653170,1292291314,1292291250,1303424722,1351330465,1350543329,1292842226,1292842098,1292031218,1292031090,1306569426,1350542113,352355346],
  [1883449746,1561510370,2071648514,1560723938,2068502786,891341298,1134084450,1560461794,2067716354,890554866,1130938786,889768434,1127793090,1136711890,1523742742,1560330722,2067585154,890292722,1130676642,889506290,1127530946,1133566290,1520597014,889244146,1127268802,1130420626,1517451286,1127274898,1514305558,71465137,71465121,1883455888,1561516512,2071642368,1560730080,2068496640,891347440,1134090592,1560467936,2067710208,890561008,1130944928,889774576,1127799232,1136705744,1523718166,1560336864,2067579008,890298864,1130682784,889512432,1127537088,1133560144,1520572438,889250288,1127274944,1130414480,1517426710,1127268752,1514280982,71440561,71440529,2407530518,2404384790,203686007,2403598358,203817077,204079219,204079155,2403336214,203030645,203292787,203292723,202506355,202506291,201719861,71434417,1514306000,1883449746,1883455888,1883455872,1514306000,71440882,71465456,71465440,1561510370,1561516512,202506660,2407530518,1511156164,1511131588,202506628,1560723938,1560730080,201720260,2404384790,1510369700,1510345124,201720196,1560461794,1560467936,201458116,2403598358,1510107492,1510082916,201457988,1560330722,1560336864,201327044,2403336214,1509976292,1509951716,201326788],
  [1660953058,1664100818,1376961458,1644175842,1376674738,1376519090,1449136066,2214592802,2217895170,2214748418,1147144130,167912946,1766107233,1762955363,1245451138,2214723746,2217763970,2214617218,1147143106,167781874,1765845089,1762693219,1245449090,1242303346,1181639474,1181483826,1379664482,927103345,927103329,923958499,167806274,1660977632,1664125392,1380107184,1644200416,1379820464,1379664816,1449922496,2214617376,2217870592,2214723840,1147930560,167937520,1766082641,1762930771,1242305408,2214748320,2217739392,2214592640,1147929536,167806448,1765820497,1762668627,1242303360,1245449072,1180853040,1180697392,1376518752,927078769,927078737,923933907,167781696,202507507,205652337,205652273,1631585248,1511133411,1514277217,201722933,1883471985,1880301683,1660953058,1660977632,1801920627,202507507,1765820754,1765845328,1765845312,1880301683,996565235,996540659,205652020,1516634339,927078866,927103440,205652004,1664100818,1664125392,1802731633,205652337,1762668898,1762693472,1762693440,1883471985,997351793,997327217,202507316,1517420897,923934178,923958752,202507284,1644175842,1644200416,201722996,1631585248,1631585184,1628439458,201722932,2214592802,2214617376,201460852,2214723746,2214748320,201329780],
  [2566914084,1963983926,2264930434,1963197494,1160789747,486983890,1359399138,1962935350,1160783603,486721746,1359136994,1695703251,1912608802,1094713761,1296060005,2030052035,2081161762,2084307474,1231446738,2019558018,1160788707,218418418,1296052839,2019560002,1160782563,218156274,1296046693,1566573250,1232233010,922784996,218162338,1798308080,1912608976,1232233424,2019560320,1315969968,218424816,1315189648,2019558208,1315976048,218162672,1315183440,1695547603,486721696,1359136944,218156448,2516582422,2181040215,1597256608,2181302357,1597250400,1629225698,922785248,1963984019,2050753408,1509953764,993034736,2566914084,1798308080,1090529011,1963984019,1073882867,1246002096,1246002080,993034736,993034720,1081164208,1027619042,1513097444,1249642611,1077936544,1078067360,1963983926,1912608976,1074562993,2516582422,1073776561,1228932048,1249642897,2050753408,1963983894,2047615744,1249386801,1695703264,1249380657,1160782736,1160783504,1963197494,2019560320,1667252915,2181040215,1646002403,1296047024,1296060080,1962935350,2019558208,1667246771,2181302357,1645215971,1296053104,1296058992,2030052035],
  [2231631972,1980498998,2285634582,1979712566,1144268146,486984018,1359399266,2600648772,1161572083,486721874,1161572067,1128027891,1432636018,1366837874,1367100002,1962959926,1043343091,1912633426,1231446866,1679587539,1315183410,218418546,1315975954,1668033203,1376549091,218156402,172128673,1566573378,486727714,922916068,218162466,1144030704,486728144,1359143392,1668289504,1433422576,1367100144,1366837984,2019558208,1315976048,218162672,1315183440,1695547603,486721696,1359136944,218156448,2415919128,2149056707,1761638816,2181564501,1597251296,1629225826,922916320,2217770368,2149056612,1510084836,1980498067,2231631972,1144030704,1144030688,2217770368,1899892900,1446018528,1300277459,1980498067,1027619186,1144029664,1266753651,997851379,1300402291,172128688,172128672,1980498998,486728144,1745805712,2415919128,1695562082,1594111605,1266753841,2149056612,1980498966,998906289,1301082417,998113713,1300271409,1161572016,1161571984,1979712566,1668289504,1124884211,2149056707,2181564548,1178619632,1178619568,2600648772,2181564501,1526993525,1962959926,2019558208,2019557952],
  [540459157,2323411137,1912630981,2785161348,540483652,1333313265,1333313249,2785423428,540221572,1333311217,1333311201,509276337,509276321,1158233300,1386091204,2801821828,2390257698,1947248690,1061197012,1061199601,491468884,1930986514,1083605283,1061193457,490682516,1930200082,1080459555,1781563585,1044410053,1061192849,873578802,1716844784,1798030576,1716842704,1795170544,1215849440,1249909680,873578992,1061199344,540483664,491469136,540221584,490682768,1386091248,992620851,1061193200,540459088,491444560,540197008,490658192,1382945520,992614707,2088263952,540459157,1716844784,1716844768,1061199344,1061199328,509300944,509300928,1061193200,1061193184,509276368,509276352,1781563840,1784316096,1333311152,1333311136,2323411137,1798030576,1798030544,2088263952,2088394768,1080459696,1080459664,2785161348,540483664,540483600,540459088,540459024,1044410320,1044410256,2785423428,540221584,540221456,540197008,540196880,1044408272,1044408144,2801821828,1795170544,2088264208],
  [2600476866,1950370033,1950370017,2893808258,201389298,1010860529,201391314,1963986661,2088501697,2216347813,2216370292,1963986629,1084367345,202964272,2215583924,1963984583,1081221617,202177840,2600476688,201391408,1027787185,201389328,1963200229,2088507809,2216323269,2216372338,1963200165,1084361201,202939696,2215585970,1963198119,1081215473,202153264,2600470544,201366832,1027762641,201364752,1962938085,2088513889,2216321221,2216347762,1962937957,1084359153,202933552,2215561394,1962935911,1081213425,202147120,2600468496,201360688,1027760593,201358608,2902466690,2600476866,1963986661,2635079714,1963200229,2635073572,2804955266,2390507558,1962938085,2635071526,2804949122,2390501412,2804942980,2390495266,1950369840,1798316739,2902466690,2450530338,2088239299,1027809524,2088245411,1027811570,2088513574,1027811554,2088251491,1027786994,2088507428,1027786978,2088501282,1027762404,1216086227,876724979,1950370033,2088501697,1886921009,2088507809,1886914897,1804608241,1249982929,2088513889,1886912913,1801462513,1249958353,1798316785,1249933745,1215824337,876725233,2216370292,2216372338,1962937942,2216347762,1963200084,1963986514,1509954279,2215583924,2215585970,1962935958,2215561394,1963198100,1963984530,1509954277,2893808258],
  [603979810,604004370,587202610,1996492402,1696627123,1699772849,1711278898,1996490418,1695840691,1698986417,1711276850,1632920033,1616142785,1612997059,880903154,1996489522,1695578547,1698724273,1711277746,1632133601,1615356353,1612210627,880878578,1631347169,1614569921,1611424195,880854002,68289522,1613789569,1610643843,71435202,604004384,603979792,587202608,1999638128,1696602547,1699748273,1711279920,1999636144,1695816115,1698961841,1711277872,1632895441,1616118209,1612972483,881034224,1999635248,1695553971,1698699697,1711276720,1632109009,1615331777,1612186051,881009648,1631322577,1614545345,1611399619,880985072,71435248,1613764993,1610619267,68289472,1996491891,1999637617,285609013,1996489907,1999635633,285606965,1996489011,1999634737,285605941,603979810,604004384,587202611,1996491891,1696627634,1699773360,1711278387,1996489907,1695841202,1698986928,1711276339,1632920544,1613801920,1613777346,880902643,1996489011,1695579058,1698724784,1711277235,1632134112,1613795776,1613771202,880878067,1631347680,1613789632,1613765058,880853491,68289011,1614569856,1614545282,71434691,604004370,603979792,587202609,1999637617,1696603058,1699748784,1711279409,1999635633,1695816626,1698962352,1711277361,1632895952,1610656192,1610631618,881033713,1999634737,1695554482,1698700208,1711276209,1632109520,1610650048,1610625474,881009137,1631323088,1610643904,1610619330,880984561,71434737,1611424128,1611399554,68288961,1996492402,1999638128,285609012,1996490418,1999636144,285346868,1996489522,1999635248,285215796]
]
set_option maxRecDepth 20000 in
private lemma chk14 : checkChunk 186 chunk14 = true := by decide +kernel
private lemma len14 : chunk14.length = 10 := by decide +kernel
private def chunk15 : List (List ℕ) := [
  [2394906977,2394663137,2332873090,2708001426,2240342401,2237170049,1730478530,2707999506,2239555969,2236383617,1729692098,1917010273,1124932050,1124114868,188909025,2080384851,1862274484,2656118808,687866116,2708001408,637534500,1901775233,687997060,2707999488,637540516,1900988801,521279811,1124933088,453001636,1124932000,2081296053,1862280658,2659287062,687997186,2704568960,637540674,1904898433,687865986,2704567040,637534402,1904112001,520488101,1124115936,453001666,1124114880,2234549696,2231377298,1543508404,2237722016,2232156564,1544298962,2080384851,2081296053,2370477376,2234549696,2726397988,2201777540,1920186752,2237722016,2204945794,2723225666,1917010304,1900988754,1900988738,1904111908,188909024,2394906977,1862280658,1919399314,2232156564,1965218902,521279874,2080384530,2394663137,1862274484,1916222868,2231377298,1965062200,520488324,2081295892,2708001426,687866116,2289357395,687997186,2285924917,2164523625,2120402454,2707999506,687997060,2289355347,687865986,2285922869,2164523623,2120401430],
  [2476144696,2469591096,1879057746,2216616339,2216616323,2603648066,1078101473,2473783352,2466705464,1879082400,2218969505,2218969473,2600477824,1075717587,2690913957,2691723927,2829226752,2836086944,671088806,2852415510,1916223174,2839095378,2855274534,671090774,1913046726,1912784566,487067878,487068886,906498294,2694059621,2694869591,2826081024,2836062368,671090852,2852413460,1915961028,2839070802,2855272484,671088724,1912784580,1913046708,487068900,487067860,906498292,2081554883,2085511617,319615033,2473783352,2690913957,2873101350,2694059621,2873099300,1865973463,1342187475,2081554883,2473783336,2218993938,2218993922,2218969362,2218969346,1915788995,1024506597,2476144696,2691723927,2870766614,2694869591,2870764564,1862809317,1342212065,2085511617,2476144664,2216640800,2216640768,2216616224,2216616192,1912612545,1027625687,2466705464,2836086944,2199392967,2836062368,2198606535,2085249080,1024506849,2469591096,2839095378,2202564293,2839070802,2201777861,2081292344,1027625939,2216616339,2218969505,319615032],
  [2732692053,2299412419,2376573121,2299275203,2373402945,2662433412,1143304436,2293026643,2293026627,2296981092,1301247969,2293810852,1300436961,1765991841,1262519745,2289381556,553657380,2014324099,2728423478,553657602,2116166201,1862811603,2299154598,1864386742,1176219104,1862543315,2299017320,1863594104,1175408096,637537667,1595979681,2299156502,1143304416,2299156708,1864387828,2199918696,2592346816,2198345832,2352879905,1023601120,2299019492,1863595252,2199133350,2591561408,2198346918,2353667233,1023861216,2289381556,2728423478,2289381540,2299156708,2293336259,2376573024,1297065440,2299019492,2290166083,2373402784,1296254432,2661311526,1765991872,1140917203,1266788064,2732692053,553657602,2114995474,1864387828,2299410245,1864387796,1177124833,1863595252,2299272903,1863595220,1176313825,637537476,1595073984,2299274880,1140917185,2299412419,1862811603,2200179399,2591561408,2198606535,2356679552,1024506849,2299275203,1862543315,2199394117,2592346816,2198607685,2357466944,1024766945,2293026643,553657380,2015494852],
  [2788741318,2724624440,2369335492,2836842787,1930830179,2370251073,1930854723,2282547137,1922873460,2843479624,1922874452,2243457732,1930199363,1107511540,1026746582,2285449428,1966350456,2020615553,3124168774,2785808261,2377230384,2308482897,1922874672,2375788592,335680727,2383188272,2370121776,675621137,1114590640,2243457920,2285449250,1107512752,335680663,2305969332,2551890024,1972383010,2789527697,2238192931,2788741136,1026746800,2384429171,2843608960,2724624416,2786594404,1966351650,340980177,340979921,2788741318,3124168774,2377230419,2305969332,2377228371,1925700211,340979832,2384429171,675621028,2370250912,1117068147,2239764771,1113922419,2282546944,340979816,2724624440,2285449428,2836713606,2785808261,2373715329,1925701329,1925700289,2843608960,2371881108,2238192790,1113923537,1930199440,1930854544,1930829968,1024482245,2308482897,2551890024,1975937593,2786594404,2242672512,2785807908,1024482163,2836842787,2383188272,2729673248,2789527697,335680756,1964401209,335680628,2282547137,1966350456,2023383748],
  [369163330,373095680,369949952,1886920824,369163520,1883775096,1880629368,1946157255,1887414241,1882988664,1879842936,1879057701,1879056504,1879844131,1882989857,1879057480,373071104,369925376,1886914680,369138944,1883768952,1880623224,1946163367,1884268513,1882982520,1879836792,1879051589,1879050360,1879838019,1882983745,1879051336,373064960,369919232,1886912632,369132800,1883766904,1880621176,1946169447,1883482081,1882980472,1879834744,1879049605,1879048312,1879836035,1882981761,1879049288,1882989810,1879844082,1946437861,1879057650,1947224291,1950370017,1879056578,373095680,373071104,1891345127,373064960,1888199399,1885053671,1950369896,1882989810,1882989794,1882983652,1883481750,1882981606,1884268180,1887413906,1887413890,369949952,369925376,1891338983,369919232,1888193255,1885047527,1947224152,1879844082,1879844050,1879837908,1883475622,1879835862,1884262052,1887407778,1887407746,369163520,369138944,1891336935,369132800,1888191207,1885045479,1946437688,1879057650,1879057586,1879051444,1883473606,1879049398,1884260036,1887405762,1887405698,1887414241,1884268513,1946169462,1883482081,1946163316,1946157170,1883480961,369163330],
  [2635080994,2638226706,318833721,318832946,2219500933,2216355205,318833922,2635105568,2638251280,318832697,318833968,2219494789,2216349061,318832896,712507430,712509462,595066934,2640365447,2315862614,2315856486,1719144630,2640390021,2315838102,2315831974,1719145590,1929610422,1094287606,1091141878,1091142886,712509476,712507412,595066932,2643511111,2315862612,2315856484,1719145652,2643535685,2315838100,2315831972,1719144564,1929609396,1094288628,1091142900,1091141860,318769095,318771141,285274169,2635080994,2635105568,1937776867,712507430,2323681363,2323656803,1102168819,712509476,2323675283,2323650723,1099023091,595067075,1711342307,1711343315,1099024051,2638226706,2638251280,1937907937,712509462,2323681361,2323656801,1102169841,712507412,2323675281,2323650721,1099024113,595067073,1711343329,1711342289,1099023025,2640365447,2643511111,318770888,318769095,2216379680,2216355104,318770824,2640390021,2643535685,318768840,318771141,2215593248,2215568672,318768712,318832946,318833968,285274312],
  [2424097074,2423834930,319191157,2416230706,2427748435,2428010577,319191141,2415968562,2424602707,2424864849,318928999,285243513,204110067,207255793,207255777,2416099506,2423816275,2424078417,318797929,285374583,203323635,206469361,206469345,285636725,202537203,205682929,205682913,285636709,1511162067,1514307793,1514307777,2424103216,2423841072,319166581,2416236848,2427723875,2427986017,319166549,2415974704,2424578147,2424840289,318904407,285218937,204085491,207231217,207231185,2416105648,2423791715,2424053857,318773337,285350007,203299059,206444785,206444753,285612149,202512627,205658353,205658321,285612117,1511137507,1514283233,1514283201,2424078640,2423816496,319160437,2416212272,2427717731,2427979873,319160373,2415950128,2424572003,2424834145,318898231,285212793,204079347,207225073,207225009,2416081072,2423785571,2424047713,318767161,285343863,203292915,206438641,206438577,285606005,202506483,205652209,205652145,285605941,1511131363,1514277089,1514277025,3174070304,3170924560,2399172992,2424097074,2424103216,1999634884,2424078640,1999641026,1999665600,2458075168,3174070304,1514326514,1514332656,205652404,1514308080,205658546,205683120,205683104,2423834930,2423841072,1996489156,2423816496,1996495298,1996519872,2457944080,3170924560,1511180786,1511186928,202506676,1511162352,202512818,202537392,202537360,2416230706,2416236848,285606340,2416212272,285612482,285637056,285636992,2415968562,2415974704,285344196,2415950128,285350338,285374912,285374784,2416099506,2416105648,285213124,2416081072,285219266,285243840,285243584],
  [373092409,369946681,1980928228,369160249,1980141796,1983287508,1555337460,318801649,318801633,318777059,2005200946,318770917,2002055250,1998909538,1879056706,2906677409,373092610,369946882,318828866,369160450,319615266,320403730,202961250,2034270417,289206546,286060834,202174818,285274434,201388386,201390418,67170674,2466445536,2469591248,2005201072,2472736944,2002055376,1998909664,1879081408,369160512,289206672,286060960,202176992,285274560,201390560,201388496,67170800,373045305,369899577,1972576373,369113145,1972838515,1973624945,1569755504,2885695810,1530698224,1527552496,1516255602,1526766064,1513109874,1509964146,1509962082,373039161,369893433,1972551861,369107001,1972814003,1973600433,1569749360,2885689666,1530692080,1527546352,1516249458,1526759920,1513103730,1509958002,1509955938,373092409,2466445536,318799575,373045305,2105202867,2889890050,1973624932,373039161,2105227379,2889883906,1973600358,289276119,2034270592,318801552,318801536,369946681,2469591248,318774999,369899577,2105465009,2886744322,1972838484,369893433,2105489521,2886738178,1972813910,286130391,2031124864,318776992,318776960,369160249,2472736944,318768855,369113145,2102319281,2885957890,1972576308,369107001,2102343793,2885951746,1972551734,285343959,2030338432,318770880,318770816,318801649,2885695810,2034573425,2885689666,2034548913,2885814340,289276097,2906677409,369160512,369160256],
  [2013275891,2104697201,2104697185,2101551473,2101551457,2134638945,2718046226,2034549169,1963121782,2104410465,2558274082,2101264737,2558267970,1081190385,1081190369,2034262481,1962966134,2104254817,2555126308,2101109089,2555120196,1078020081,1078020065,205293553,205293537,2220917841,2215567426,2217772113,2214780962,1245477345,1245482209,2217928144,2214781392,2583828629,2215567792,2584615059,2352880817,2352880785,2483030244,2182095027,2501378756,2215561408,2501384868,2214774944,1530929585,1509959798,2217772496,2214625744,2583691413,2215412144,2584477843,2352743633,2352743569,2483036514,2182351059,2501385026,2215405888,2501378850,2214619424,1531185617,1510084726,2650800240,2181857712,1896905072,2181071312,1896118640,2149849202,1509960050,2885689666,2013275891,2217928144,2217928128,2217772496,2217772480,2637169424,2637169408,2650800240,2352880754,2791309395,2067668070,2791446579,2067530854,1245482480,1245482464,2885689666,2103910515,2889621762,318799447,2889746564,319584825,1583743219,1602236643,1530692080,1530692064,289151033,1530929506,289275991,1531185380,205293456,205293440,2104697201,2214781392,2825001041,2214625744,2824863793,1584529905,1602367969,2181857712,2181857680,2534676560,2182095122,2534408272,2182350996,1770014961,1583743329,2101551473,2215567792,2821855313,2215412144,2821718065,1581384177,1599222241,2181071312,2181071248,2533890096,2181308690,2533621808,2181564564,1766869233,1580597601,2034549169,2483036514,289276353,2034262481,2483030244,289151393],
  [1980929268,1980142836,2207814772,318801889,2550347972,2551134372,1896429780,1962972404,1967138531,1967132389,202962290,2037908322,202175858,201389426,201391442,2067674356,2667970789,2735140917,2668757219,2735927347,2198352084,2231906500,2936025284,2221329587,2567714900,202178016,2566928436,201391584,1560294644,201389504,1962974688,2987170176,2242408566,2986383744,2241622134,2233479282,1896126912,2013538035,2352886898,2232692850,1896911200,2231906418,1896124768,1560296818,1560294754,1962968544,2987164032,2242409588,2986377600,2241623156,2233473138,1896120768,2013275891,2352880754,2232686706,1896905056,2231900274,1896118624,1560290674,1560288610,373092409,2067674356,1962974688,2067674340,1962968544,2067668198,2067533028,1879049943,373092409,318799575,2105202867,1973624932,2105227379,1973600358,2034270592,318801536,1980929268,2667970789,2282631380,2987170176,2105465249,2013535959,2216640832,2987164032,2105489761,2013273815,2216616256,521797861,1967137337,522059973,989922273,1980142836,2668757219,2281844916,2986383744,2102319521,2013529815,2216378656,2986377600,2102344033,2013267671,2216354080,522060003,1967131193,521797827,989897697,318801889,2013538035,1963146356,2013275891,1963121782,2566921779,318799649,1962972404,2936025284,373092376]
]
set_option maxRecDepth 20000 in
private lemma chk15 : checkChunk 196 chunk15 = true := by decide +kernel
private lemma len15 : chunk15.length = 10 := by decide +kernel
private def chunk16 : List (List ℕ) := [
  [2435870325,2435845749,587209154,2315305394,2050795425,2050770851,503762402,2315567474,2050789281,2050764707,503500258,2000421497,1194905074,1191759346,1792607410,2315829490,2050787233,2050762659,503369186,2000422519,1194642930,1191497202,1789461810,2000424565,1194380786,1191235058,1786316082,587233330,506520882,503375154,1191241122,2432724597,2432700021,587233728,2315311536,2047649681,2047625107,503768544,2315573616,2047643537,2047618963,503506400,1997275769,1194911216,1191765488,1792606384,2315835632,2047641489,2047616915,503375328,1997276791,1194649072,1191503344,1789460784,1997278837,1194386928,1191241200,1786315056,587208752,506514736,503369008,1191234976,2030086065,2030079921,285215865,2030077873,285346935,285609077,285609013,2457960627,2458091697,319161461,2457936179,2458067249,319160437,2435870325,2432724597,1999637956,2457960627,2755665186,2755689760,1954638131,2457936179,2755664162,2755688736,1954662579,2030084725,2047641362,2050787088,1015022003,2435845749,2432700021,1996492228,2458091697,2752519442,2752544016,1954662705,2458067249,2752518418,2752542992,1954638001,2030060149,2047616802,2050762528,1015022001,2315305394,2315311536,285609412,2030086065,1997279170,2000424896,285609348,2315567474,2315573616,285347268,2030079921,1997277122,2000422848,285347140,2315829490,2315835632,285216196,2030077873,1997276098,2000421824,285215940],
  [2013275506,3093300305,2013276003,3090153553,2013400805,2653946129,2657092630,2657093233,2657093217,2838495828,2789088836,2838633012,2788951588,1577217268,1761791330,2653946481,2653946465,2841642578,2792233538,2841779762,2792096290,1577110898,1761635556,1900051313,1900051297,1651542481,1651542465,1648394705,1648394689,172131825,172131809,3090290768,2792096592,2583829653,2792233776,2584615187,1594025456,1761797600,2185238961,2185238929,2534677073,2182095123,2534408785,2181310613,1761791216,1577110880,3090153552,2788951760,2583692437,2789088944,2584477971,1593869808,1761641952,2185494993,2185494929,2533891633,2182351123,2533623345,2181566613,1761635696,1577217248,2657092720,2181073360,1526761968,2653945968,2181857712,1527546352,2013275506,3090290768,2013275490,3090153552,2013400292,2653946640,2653946624,2657092720,2657092704,2838495317,2789088324,2838632501,2788951106,1580598517,1770015075,2653945968,2653945952,2841642067,2792232996,2841779251,2792095778,1583743347,1766863077,1900050800,1900050784,1648681424,1648681408,1648394704,1648394688,172131824,172131808,3093300305,2792096592,2583830164,2788951760,2584615698,1594025969,1770146273,2181857712,2181857680,2534676560,2182095122,2534408272,2182350996,1770014961,1583743329,3090153553,2792233776,2583692948,2789088944,2584478482,1593870321,1766994401,2181073360,2181073296,2533891120,2181310738,2533622832,2181566612,1766863217,1580598497,2657093233,2185494993,1526762481,2653946481,2185238961,1527546865],
  [3006405782,2873321585,2694894167,2416051927,2299412195,2869167201,2870502420,2822934865,2299274979,2775511329,2843221762,2338134193,2338134177,1316995057,1316995041,2754779857,2293026419,2273089873,2105178898,2620660388,1967132485,1181966321,1176025332,2689124916,1983776455,1165027313,1165027297,1732437425,1595073715,1161856465,1161856449,2416843958,2725275985,3026190360,2218802545,2105178928,1970283825,990708208,2870502512,2953839782,2835356311,2722155312,2287149920,2287018832,1176026608,2689387312,2654257984,2620660544,1141679600,1594263537,1578241267,2249329827,1141678512,2826105648,2692507985,2695655505,2792102704,2836136019,1986928017,1986927889,2757949616,2216354160,2885951746,3006405782,2416843958,2298623204,2870502512,2695655478,2869167200,2873321504,2826105648,2298481892,2338134224,2338134208,2772341568,2840069192,1313842672,1313842656,2757949616,2292214900,2623799491,1970283810,2273089840,2102057237,1178813936,1178813920,2692245587,1986927782,1732437456,1594263252,1161856496,1161856480,1165027248,1165027232,2873321585,2725275985,2290297185,2953839782,2836136086,2293026608,1176313841,2692507985,2657378593,1595074032,1578241268,2623799585,1140918257,2249329860,1140917201,2416051927,2722155312,3023051520,2216354160,2102057297,1967132496,989897713,2822934865,2689387312,2694894128,2792102704,2835356212,1983776656,1983776528,2754779857,2218802545,2886732360],
  [2702065058,2701141410,3089342502,2120428978,2279176370,2306260897,2295047222,2117127602,2689128536,2275219762,2097372215,2819529779,2306260161,2021025447,2097372290,2704600512,2818606528,2127004343,553786534,2873043232,688529480,2127004311,689045891,2275220832,689059880,2120428599,687875112,2285950006,2164531304,2117127424,2701141923,3006795926,2292553010,688919715,2068605048,2013922999,2100503607,2120429491,553786535,352459959,3007607488,2127003827,553786498,352459831,2117128115,687875458,2117127859,688529570,2127243571,2164531618,2127243315,2704600512,2701141923,3092853890,2120429491,2277355699,2306260384,2295047735,2117128115,2689129049,2274179379,2097372726,2819530290,2306260672,2021024934,2097372710,2702065058,2818606528,2127003830,553786535,2871762066,688919812,2127003798,687875458,2274310497,689060098,2120429110,689045762,2285950519,2164531817,2120429078,2701141410,3006795926,2292553523,688529570,2068605561,2013922486,2100504118,2120428978,553786534,352459958,3007607488,2127004338,553786406,352459830,2117127602,689045891,2117127346,688919715,2127244082,2164532131,2127243826],
  [705432868,2703142244,2089761401,2701301092,2441915047,2700056163,2081201241,2114232692,537174372,2690677910,2089761385,2838817878,2131526739,2214659458,2081201412,2702114753,2781263569,2285449556,3005246276,2063913174,2098433139,2098433107,2705673616,2131527088,2097645509,2701303200,2280114291,2698457409,2097645445,2081201584,2271636819,705432592,544252176,2703141971,337513843,537174288,337513779,2702112611,2781025456,2276962419,3037466916,2271896915,1963638904,338298227,2115044211,2080440273,2115043955,3005401379,2116190547,2086621521,2116190291,705432868,2705673616,2086621304,2702112611,2438793414,2699792484,2080439864,2115044211,545268067,2698457188,2086621288,2841939511,2130765364,2219972997,2080439848,2703142244,2702114753,2280114292,2131527088,2098433442,2699245344,2098433410,2080440273,2271636788,2702904884,337513844,705822736,545292561,545267985,337513812,2701303200,2781025456,2288596787,3005401379,2064675511,2097645172,2097645108,2701301092,2781263569,2278385780,3037466916,2271376692,1964401273,335680884,2114232692,3005246276,2116084532,2081201584,2114232436,2089761584,2116084276],
  [3104971139,3108116865,3065315400,2475956165,2844438214,2844413638,2211011688,2472808389,2847577924,2847553348,2207841384,2657124408,2721225764,2718080020,1555363960,1975527670,1972388212,2101578961,2702905283,2702907329,2092413623,2761129264,2280114387,2280376529,2246914104,2457961143,2847579920,2847555360,2724369536,2787391078,337513939,340659665,340659601,2702112707,2702114753,2089243257,2764250288,2276962515,2277224657,2243743800,2457936505,2844440208,2844415648,2724232448,2787528292,338298323,341444049,341443921,2115044307,2115045329,2246914164,2550605156,2208628016,2207841584,1555364272,3104971139,2702905283,2277224566,2702112707,2280376436,2699251472,2101579138,2115044307,545268163,2702114358,341443830,2702906932,340659572,545399059,340659556,3108116865,2702907329,2276962422,2702114753,2280114292,2699245344,2098433410,2115045329,545399233,2702112310,338298102,2702904884,337513844,545267985,337513812,2761129264,2764250288,2288603025,2550605156,2291772113,2288601809,2472808192,2475956165,1975527670,2981593668,2457936505,2744391493,1975527542,2092413492,2472808389,1972388212,2978423366,2457961143,2741243781,1972387956,2089243190],
  [721420322,721444882,704643122,2958070097,2770103090,2770078514,2745175874,2957277585,2769314610,2769290034,2742028162,2252497361,1598052339,1598076913,1242101234,2502984657,2014446562,2014471122,2473591682,2416968610,1990724450,1990749010,1085350898,2417757026,1987576738,1987601298,1082180594,209322994,1762681315,1765827041,209585090,721444896,721420304,704643120,2958045537,2773248816,2773224240,2744389440,2957253025,2772460336,2772435760,2741241728,2252472801,1594906611,1594931185,1242103280,2499838945,2017592288,2017616848,2472805248,2420114336,1990749024,1990724432,1085481968,2420902752,1987601312,1987576720,1082311664,209585136,1762656723,1765802449,209322944,2958070608,2958046048,3070697525,3271557190,2504680336,2504655776,285609141,2957278096,2957253536,3070410807,3271557252,2503895888,2503871328,285344887,2502984144,2499838432,369098809,721420322,721444896,704643123,2958070608,2770102579,2770078003,2745175363,2957278096,2769314099,2769289523,2742027651,2251326928,1598051826,1598076400,1242101747,2502984144,2014446051,2014470611,2473591171,2416968099,1990723939,1990748499,1085350387,2417756515,1987576227,1987600787,1082180083,209322483,1765802466,1765827040,209584579,721444882,721420304,704643121,2958046048,2773248305,2773223729,2744388929,2957253536,2772459825,2772435249,2741241217,2248181216,1594906098,1594930672,1242103793,2499838432,2017591777,2017616337,2472804737,2420113825,1990748513,1990723921,1085481457,2420902241,1987600801,1987576209,1082311153,209584625,1762656722,1762681296,209322433,2958070097,2958045537,3070697524,3271557252,2504679825,2504655265,285609140,2957277585,2957253025,3070410806,3271557190,2503895377,2503870817,285344886,2502984657,2499838945,369098808],
  [754974754,754999314,744538162,3242755953,2435894770,2432749042,2436663265,3211134946,3294675746,3294681874,2674052530,2956758993,2956758977,2956734403,3070968101,3211133922,3294676642,3294682770,2673921458,2956756945,2956756929,2956732355,3070705957,3460039234,2050818546,2047672818,285640117,2030109170,2433516659,2436662385,285640101,754999328,754974736,744538160,3239610225,2435900912,2432755184,2433517521,3211921376,3294682912,3294676752,2674058672,2953613281,2953613249,2953588675,3070961941,3211920352,3294681760,3294675600,2673927600,2953611233,2953611201,2953586627,3070699797,3456893504,2050819568,2047673840,285615541,2030110192,2433492083,2436637809,285615509,3242755440,3239609712,3376638001,3556901958,3071746419,3074892145,3074892081,3556770886,3071484275,3074630001,3074629937,2923564513,286395891,289541617,289541553,3211134435,3211920865,3211920737,3556771076,3187676580,3187675540,369230967,3211133411,3211919841,3211919585,3556770052,3187674532,3187673492,369229943,754974754,754999328,744538163,3242755440,2436638194,2436662768,2436662752,3211134435,3294675235,3294681363,2676033971,2956758480,2956758464,2956733890,3074654500,3211133411,3294676131,3294682259,2676027827,2956756432,2956756416,2956731842,3074629924,3460038692,2050819059,2047673331,289541556,2030109683,2433517170,2436662896,289541540,754999314,754974736,744538161,3239609712,2433492466,2433517040,2433517008,3211920865,3294682401,3294676241,2676165041,2953612768,2953612736,2953588162,3071508756,3211919841,3294681249,3294675089,2676158897,2953610720,2953610688,2953586114,3071484180,3456892948,2050820081,2047674353,286395828,2030110705,2433492594,2436638320,286395796,3242755953,3239610225,3372708912,3556771076,3070724466,3070730608,3070730544,3556770052,3070699890,3070706032,3070705968,2919663072,285615602,285640176,285640112,3211134946,3211921376,3211921248,3556901958,3187677093,3187676053,369230966,3211133922,3211920352,3211920096,3556770886,3187675045,3187674005,369099894],
  [754974854,3446075448,3513316482,3442905176,3510146180,3542184984,3137470695,725776785,725515414,3310004884,3004492006,3313175186,3003680998,2124654577,2124654561,3292824273,725384342,3014590321,3004229862,3013779313,3003418854,3013778769,1972437458,725385601,725386262,2942370194,2992940324,2939199892,2989819202,2124653809,1972438354,3446075961,3526549648,3340559648,3513316400,2903738293,3341869328,369114233,3328231600,3215474996,2989819344,1972438512,2942371248,2886084005,2886864789,369114201,3442905689,3529670800,3340272960,3510146128,2902953939,3344990480,369898617,3325061328,3214689618,2992940464,1972676080,2939200976,2886864323,2886084499,369898553,725386640,3512785040,3004231136,3509614736,3003420128,3230674258,1989185008,754974736,725384464,3294676241,3211134275,3291505937,3207994661,3137471089,1989183856,3292823760,3330214065,370809269,3327043793,371065299,3164831985,371065043,754974854,3446075961,3514104960,3442905689,3510934656,3542185728,3137471206,725386640,725386624,3310004373,3004492519,3313174675,3003681511,2124654064,2124654048,3292823760,725514391,3014589808,3014589792,3013778800,3013778784,3013779280,1972437971,725385600,725776512,2944450963,2991769893,2941280661,2994891075,2124654320,1972438867,3446075448,3529670800,3350293793,3512785040,2903737780,3349825809,371064952,3330214065,3215475509,2996258160,1972439025,2942756272,2886084516,2886864276,371064920,3442905176,3526549648,3349506369,3509614736,2902953426,3349041425,370808952,3327043793,3214690131,2996002160,1972676593,2939586000,2886864834,2886083986,370808888,725776785,3513316400,3004231649,3510146128,3003420641,3230674771,1989185521,754974736,725514513,3294676752,3211134786,3291506448,3207995172,3137470576,1989184369,3292824273,3328231600,369898932,3325061328,369114578,3154129136,369114322],
  [3409997108,3406851380,3305907618,3406064948,3552096034,3552071442,2475915762,3405802804,3552095010,3552070418,2472770034,3241588705,3242375073,3243935121,2741205426,3254832610,3411042921,3411018345,2977497522,2902786546,3231625334,3230838902,2744351986,2902524402,3228479670,3227693238,2741206258,3070297522,3238036867,3241182593,2472770738,3409972532,3406826804,3305932192,3406040372,3551833888,3551809296,2475916784,3405778228,3551832864,3551808272,2472771056,3238442961,3239229329,3243910561,2741206448,3254838752,3407897177,3407872601,2977498544,2902787568,3231600758,3230814326,2744350960,2902525424,3228455094,3227668662,2741205232,3070296496,3238012291,3241158017,2472769712,3255275491,3255281633,385879161,3427795872,3426749729,3423604003,385879097,3406455417,3406430841,3463970872,3489697184,3231626608,3230840176,369231287,3489959264,3228480944,3227694512,369493429,3556902024,3188195560,3188196568,369493301,3406193273,3406168697,3463970870,3489695136,3231620464,3230834032,369230263,3489957216,3228474800,3227688368,369492405,3556900998,3188196582,3188195542,369492149,3409997108,3409972532,3306837859,3255275491,3409997092,3409972516,2981479283,3406455417,3548150883,3548126291,2478900211,2903229427,3234636469,3233850037,2747336627,3406193273,3548149859,3548125267,2475754483,2902967283,3231490869,3230704437,2744190899,3241182688,3243934944,3242374864,2744189811,3078693235,3238442690,3241588416,2475755315,3406851380,3406826804,3306862433,3255281633,3406851348,3406826772,2981480305,3406430841,3547888737,3547864145,2478901233,2903230449,3234611893,3233825461,2747335601,3406168697,3547887713,3547863121,2475755505,2902968305,3231466293,3230679861,2744189873,3238036944,3240789200,3242350304,2744190833,3078824305,3238418114,3241563840,2475754289,3406064948,3406040372,3467907639,3489697184,3234637553,3233851121,369492216,3489695136,3231491953,3230705521,369493238,3557164166,3187676071,3187677079,369493174,3405802804,3405778228,3467907637,3489959264,3234631409,3233844977,369230072,3489957216,3231485809,3230699377,369231094,3556901958,3187677093,3187676053,369230966,3254832610,3254838752,385879348,3427795872,3427795616,3424649890,385879092]
]
set_option maxRecDepth 20000 in
private lemma chk16 : checkChunk 206 chunk16 = true := by decide +kernel
private lemma len16 : chunk16.length = 10 := by decide +kernel
private def chunk17 : List (List ℕ) := [
  [3593519170,3590373442,3410162297,3590379554,3410137721,3410113145,3259204311,3422604770,3493907794,3490762082,2906884085,3489975650,2906886131,2906892273,3029388658,3392931575,3479470419,3480256849,3215524210,3477111121,3214737778,3213951346,3029394674,3262849906,2889679346,2886533618,2902959349,2885747186,2903745779,2906891505,2399176950,3593525312,3590379584,3407016569,3590373408,3406991993,3406967417,3256058599,3422610912,3493913936,3490768224,2903738357,3489981792,2903740403,2903746545,3029394800,3389785847,3479445859,3480232289,3215525232,3477086561,3214738800,3213952368,3029388528,3263112048,2889680368,2886534640,2902953205,2885748208,2903739635,2906885361,2399152374,3593500736,3590355008,3406230137,3590348832,3406205561,3406180985,3255272167,3422586336,3493889360,3490743648,2902951925,3489957216,2902953971,2902960113,3029370224,3388999415,3479439715,3480226145,3215500656,3477080417,3214714224,3213927792,3029363952,3259966320,2889655792,2886510064,2902951157,2885723632,2903737587,2906883313,2399146230,3422605283,3422611425,3396862072,3422586849,3393716344,3390570616,3355648119,3573577792,3261563123,3262349553,3188493792,3259203825,3187707360,3187706320,2399177200,3392931062,3389785334,3355934965,3388998902,3356721395,3359867121,385876089,3593519170,3593525312,3410161784,3593500736,3410137208,3410112632,3259203798,3422605283,3494317266,3494319312,2906883572,3494294736,2906885618,2906891760,3029389171,3392931062,3477129554,3477135696,3215524723,3477111120,3214738291,3213951859,3029395187,3262849395,2890059250,2890065392,2902959860,2890040816,2903746290,2906892016,2399177463,3590373442,3590379584,3407016056,3590355008,3406991480,3406966904,3256058086,3422611425,3491171554,3491173600,2903737844,3491149024,2903739890,2903746032,3029395313,3389785334,3473983842,3473989984,3215525745,3473965408,3214739313,3213952881,3029389041,3263111537,2886913522,2886919664,2902953716,2886895088,2903740146,2906885872,2399152887,3590379554,3590373408,3406229624,3590348832,3406205048,3406180472,3255271654,3422586849,3490385122,3490387168,2902951412,3490362592,2902953458,2902959600,3029370737,3388998902,3473197410,3473203552,3215501169,3473178976,3214714737,3213928305,3029364465,3259965809,2886127090,2886133232,2902951668,2886108656,2903738098,2906883824,2399146743,3422604770,3422610912,3396862585,3422586336,3393716857,3390571129,3355648118,3573577792,3261563634,3262350064,3188494305,3259204336,3187707873,3187706833,2399177713,3392931575,3389785847,3355492596,3388999415,3355468018,3355443440,385876088]
]
set_option maxRecDepth 20000 in
private lemma chk17 : checkChunk 216 chunk17 = true := by decide +kernel
private lemma len17 : chunk17.length = 1 := by decide +kernel

private lemma all_noninst_checked (i : ℕ) (hge : 46 ≤ i) (hlt : i < 217) :
    ∃ reps, checkMoves i (P_list.getD i 0) allMoves reps = true :=
  if h0 : i < 56 then from_chunk chk0 (by omega) (by rw [len0]; omega) else
  if h1 : i < 66 then from_chunk chk1 (by omega) (by rw [len1]; omega) else
  if h2 : i < 76 then from_chunk chk2 (by omega) (by rw [len2]; omega) else
  if h3 : i < 86 then from_chunk chk3 (by omega) (by rw [len3]; omega) else
  if h4 : i < 96 then from_chunk chk4 (by omega) (by rw [len4]; omega) else
  if h5 : i < 106 then from_chunk chk5 (by omega) (by rw [len5]; omega) else
  if h6 : i < 116 then from_chunk chk6 (by omega) (by rw [len6]; omega) else
  if h7 : i < 126 then from_chunk chk7 (by omega) (by rw [len7]; omega) else
  if h8 : i < 136 then from_chunk chk8 (by omega) (by rw [len8]; omega) else
  if h9 : i < 146 then from_chunk chk9 (by omega) (by rw [len9]; omega) else
  if h10 : i < 156 then from_chunk chk10 (by omega) (by rw [len10]; omega) else
  if h11 : i < 166 then from_chunk chk11 (by omega) (by rw [len11]; omega) else
  if h12 : i < 176 then from_chunk chk12 (by omega) (by rw [len12]; omega) else
  if h13 : i < 186 then from_chunk chk13 (by omega) (by rw [len13]; omega) else
  if h14 : i < 196 then from_chunk chk14 (by omega) (by rw [len14]; omega) else
  if h15 : i < 206 then from_chunk chk15 (by omega) (by rw [len15]; omega) else
  if h16 : i < 216 then from_chunk chk16 (by omega) (by rw [len16]; omega) else
  from_chunk chk17 (by omega) (by rw [len17]; omega)

private theorem table_P : ∀ i < 217, grundy (boardOf (P_list.getD i 0)) = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases hinst : i < 46
    · exact inst_P i hinst
    · obtain ⟨reps, hreps⟩ := all_noninst_checked i (by omega) hi
      rw [grundy_unfold]
      apply mex_eq_zero_of_notMem
      rintro ⟨T, hT, h0⟩
      obtain ⟨isCol, line, hl, sub, hs1, hs2, hand, rfl⟩ := exists_moveMask hT
      obtain ⟨code, hcode⟩ := checkMoves_sound i (P_list.getD i 0) allMoves reps hreps
        (isCol, line, sub) (mem_allMoves hl hs1 hs2) hand
      rw [← boardOf_xor_eq_sdiff hand] at h0
      exact checkOneStep_sound hcode (fun t ht => ih t ht (by omega)) h0

private lemma op0_eq : boardOf 32505855 = (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5) \ ({5} ×ˢ Finset.Icc 1 1) := by decide +kernel
private lemma op1_eq : boardOf 30408703 = (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5) \ ({5} ×ˢ Finset.Icc 1 2) := by decide +kernel
private lemma op2_eq : boardOf 26214399 = (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5) \ ({5} ×ˢ Finset.Icc 1 3) := by decide +kernel

private lemma op0_chk : checkOneStep 217 32505855 3628238096 = true := by decide +kernel
private lemma op1_chk : checkOneStep 217 30408703 3618902213 = true := by decide +kernel
private lemma op2_chk : checkOneStep 217 26214399 3400828400 = true := by decide +kernel

end OMA.Sol_nim21_5x5

open Finset OMA.S_square_boards_in_two_dimensional_nim21
  OMA.R_square_boards_in_two_dimensional_nim21_R1
  OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1
  OMA.Sol_nim21_5x5 in
theorem OMA.solution : OMA.R_square_boards_in_two_dimensional_nim21_R1_H2_R1.H1 := by
  change grundy (Finset.Icc 1 5 ×ˢ Finset.Icc 1 5) = 0
  rw [grundy_unfold]
  apply mex_eq_zero_of_notMem
  rintro ⟨T, hT, h0⟩
  obtain ⟨k, hk1, hk5, heq⟩ := opening hT
  rw [heq] at h0
  by_cases hbig : 5 ≤ k + 1
  · exact long_opening (by omega) (by decide) hbig h0
  · have hk3 : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk3 with rfl | rfl | rfl
    · rw [← op0_eq] at h0; exact checkOneStep_sound op0_chk table_P h0
    · rw [← op1_eq] at h0; exact checkOneStep_sound op1_chk table_P h0
    · rw [← op2_eq] at h0; exact checkOneStep_sound op2_chk table_P h0
