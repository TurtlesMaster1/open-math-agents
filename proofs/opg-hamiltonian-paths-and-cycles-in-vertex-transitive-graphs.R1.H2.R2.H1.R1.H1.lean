import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R2_H1_R1

-- Step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R2.H1.R1.H1
-- Credit: @TurtlesMaster1

namespace OMA.OpgHam2d4

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

section BaseHelpers

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def walkOfChain : ∀ (l : List V) (h : l ≠ []) (_ : l.IsChain G.Adj),
    { p : G.Walk (l.head h) (l.getLast h) // p.support = l }
  | [_], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | x :: y :: rest, _, hc =>
    have hxy : G.Adj x y := (List.isChain_cons_cons.mp hc).1
    have hrest : (y :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hc).2
    let r := walkOfChain (y :: rest) (List.cons_ne_nil y rest) hrest
    ⟨SimpleGraph.Walk.cons hxy r.1, congrArg (x :: ·) r.2⟩

private lemma hamiltonian_of_list (l : List V) (hne : l ≠ []) (hc : l.IsChain G.Adj)
    (hnd : l.Nodup) (hlen : l.length = Fintype.card V) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let ⟨p, hp⟩ := walkOfChain l hne hc
  have hmem : ∀ a : V, a ∈ l := by
    have huniv : l.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hnd, hlen]
    intro a
    exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ a)
  refine ⟨l.head hne, l.getLast hne, p, fun a => ?_⟩
  rw [hp]
  exact le_antisymm (List.nodup_iff_count_le_one.mp hnd a) (List.count_pos_iff.mpr (hmem a))

private lemma isRegular_of_vt [DecidableRel G.Adj] (hvt : IsVertexTransitive G) (u₀ : V) :
    G.IsRegularOfDegree (G.neighborSet u₀).ncard := by
  intro v
  obtain ⟨f, hf⟩ := hvt u₀ v
  have himg : f '' G.neighborSet u₀ = G.neighborSet v := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [SimpleGraph.mem_neighborSet] at hx ⊢
      rw [← hf]
      exact f.map_rel_iff.mpr hx
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      rw [SimpleGraph.mem_neighborSet] at hw ⊢
      exact f.map_rel_iff.mp (by rwa [hf, f.apply_symm_apply])
  have hcard : (G.neighborSet v).ncard = (G.neighborSet u₀).ncard := by
    rw [← himg]
    exact Set.ncard_image_of_injective _ f.injective
  rw [SimpleGraph.degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  exact hcard

private lemma isChain_reverse {l : List V} (hc : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hc.imp (fun _ _ h => h.symm)

private lemma isChain_append {a b : List V} (ha : a ≠ []) (hb : b ≠ [])
    (hca : a.IsChain G.Adj) (hcb : b.IsChain G.Adj) (hlink : G.Adj (a.getLast ha) (b.head hb)) :
    (a ++ b).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hca, hcb, fun x hx y hy => ?_⟩
  rw [List.getLast?_eq_some_getLast ha, Option.mem_some_iff] at hx
  rw [List.head?_eq_some_head hb, Option.mem_some_iff] at hy
  rwa [← hx, ← hy]

private lemma isChain_take {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.take m).IsChain G.Adj := hc.take m

private lemma isChain_drop {l : List V} (hc : l.IsChain G.Adj) (m : ℕ) :
    (l.drop m).IsChain G.Adj := hc.drop m

private lemma exists_longest_path (hne_v : Nonempty V) :
    ∃ l : List V, l ≠ [] ∧ l.IsChain G.Adj ∧ l.Nodup ∧
      ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length := by
  classical
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ l : List V, l.length = m ∧ l.IsChain G.Adj ∧ l.Nodup
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hne_v
  obtain ⟨v₀⟩ := hne_v
  have h1 : 1 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    exact ⟨[v₀], rfl, List.isChain_singleton v₀, List.nodup_singleton v₀⟩
  let M := S.max' ⟨1, h1⟩
  have hM : M ∈ S := Finset.max'_mem S ⟨1, h1⟩
  have hMge : 1 ≤ M := Finset.le_max' S 1 h1
  obtain ⟨l, hlen, hc, hnd⟩ := (Finset.mem_filter.mp hM).2
  have hne : l ≠ [] := fun e => by simp [e] at hlen; omega
  refine ⟨l, hne, hc, hnd, fun l' hc' hnd' => ?_⟩
  have hle : l'.length ≤ Fintype.card V := hnd'.length_le_card
  have hmem : l'.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨l', rfl, hc', hnd'⟩⟩
  rw [hlen]
  exact Finset.le_max' S l'.length hmem

private lemma adj_head_mem_of_longest {l : List V} (hne : l ≠ [])
    (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length)
    {w : V} (hw : G.Adj w (l.head hne)) : w ∈ l := by
  by_contra hnot
  have hc' : (w :: l).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hne, Option.mem_some_iff] at hy
      rwa [← hy], hc⟩
  have hnd' : (w :: l).Nodup := List.nodup_cons.mpr ⟨hnot, hnd⟩
  have hle := hmax (w :: l) hc' hnd'
  simp at hle

private lemma adj_last_mem_of_longest {l : List V} (hne : l ≠ [])
    (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ l.length)
    {w : V} (hw : G.Adj w (l.getLast hne)) : w ∈ l := by
  have hne' : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  have hmem := adj_head_mem_of_longest hne' (isChain_reverse hc) (List.nodup_reverse.mpr hnd)
    (fun l' hc' hnd' => by rw [List.length_reverse]; exact hmax l' hc' hnd')
    (by rwa [List.head_reverse])
  exact List.mem_reverse.mp hmem

private lemma exists_cross_edge (hconn : G.Connected) {s : List V} (hs : s ≠ [])
    (hlt : s.length < Fintype.card V) (hnd : s.Nodup) :
    ∃ w : V, w ∉ s ∧ ∃ x ∈ s, G.Adj w x := by
  have hne_univ : s.toFinset ≠ Finset.univ := by
    intro h
    have hc : s.toFinset.card = Fintype.card V := by rw [h, Finset.card_univ]
    rw [List.toFinset_card_of_nodup hnd] at hc
    omega
  obtain ⟨u, hu⟩ : ∃ u : V, u ∉ s := by
    by_contra! hall
    apply hne_univ
    ext x; simp [hall x]
  let a : V := s.head hs
  obtain ⟨p⟩ := hconn.preconnected u a
  have aux : ∀ {x y : V} (q : G.Walk x y), x ∉ s → y ∈ s → ∃ w, w ∉ s ∧ ∃ z ∈ s, G.Adj w z := by
    intro x y q
    induction q with
    | nil => intro hx hy; exact absurd hy hx
    | @cons x z y hxz q' ih =>
      intro hx hy
      by_cases hz : z ∈ s
      · exact ⟨x, hx, z, hz, hxz⟩
      · exact ih hz hy
  exact aux p hu (List.head_mem hs)

private lemma cycle_length_eq_card (hconn : G.Connected) {c : List V} (hcne : c ≠ [])
    (hcc : c.IsChain G.Adj) (hnd : c.Nodup) (hclose : G.Adj (c.getLast hcne) (c.head hcne))
    (hmax : ∀ l' : List V, l'.IsChain G.Adj → l'.Nodup → l'.length ≤ c.length) :
    c.length = Fintype.card V := by
  by_contra hne_len
  have hlt : c.length < Fintype.card V := lt_of_le_of_ne hnd.length_le_card hne_len
  obtain ⟨w, hw_not, x, hx_mem, hwx⟩ := exists_cross_edge hconn hcne hlt hnd
  obtain ⟨r, hr, hxr⟩ := List.getElem_of_mem hx_mem
  have hwx' : G.Adj w (c.get ⟨r, hr⟩) := by simpa [hxr] using hwx
  let a := c.drop r
  let b := c.take r
  have ha_len : a.length = c.length - r := by simp [a]
  have ha_ne : a ≠ [] := fun e => by have := congrArg List.length e; simp [ha_len] at this; omega
  have ha_head : a.head ha_ne = c.get ⟨r, hr⟩ := by rw [List.head_eq_getElem_zero]; simp [a]
  let rot := a ++ b
  have hrot_perm : rot.Perm c := List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hrot_nd : rot.Nodup := hrot_perm.nodup_iff.mpr hnd
  have hrot_len : rot.length = c.length := hrot_perm.length_eq
  have hrot_ne : rot ≠ [] := fun e => by
    simp [e] at hrot_len; exact hcne (List.eq_nil_of_length_eq_zero hrot_len.symm)
  have hrot_head : rot.head hrot_ne = c.get ⟨r, hr⟩ :=
    (List.head_append_of_ne_nil ha_ne).trans ha_head
  have hrot_chain : rot.IsChain G.Adj := by
    by_cases hr0 : r = 0
    · simp [rot, a, b, hr0, hcc]
    · have hb_len : b.length = r := by simp [b]; omega
      have hb_ne : b ≠ [] := fun e => by have := congrArg List.length e; simp [hb_len] at this; omega
      have ha_last : a.getLast ha_ne = c.getLast hcne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [a, ha_len]; congr 1; omega
      have hb_head : b.head hb_ne = c.head hcne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp [b]
      exact isChain_append ha_ne hb_ne (isChain_drop hcc r) (isChain_take hcc r)
        (by rw [ha_last, hb_head]; exact hclose)
  have hw_not_rot : w ∉ rot := fun h => hw_not (hrot_perm.subset h)
  have hc' : (w :: rot).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hrot_ne, Option.mem_some_iff] at hy
      rw [← hy, hrot_head]; exact hwx', hrot_chain⟩
  have hle := hmax (w :: rot) hc' (List.nodup_cons.mpr ⟨hw_not_rot, hrot_nd⟩)
  simp [hrot_len] at hle

private lemma posa_cycle {l : List V} (hne : l ≠ []) (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (i : ℕ) (hi : i + 1 < l.length)
    (h1 : G.Adj (l[0]'(by omega)) (l[i + 1]'hi))
    (h2 : G.Adj (l[l.length - 1]'(by omega)) (l[i]'(by omega))) :
    ∃ c : List V, ∃ hce : c ≠ [], c.length = l.length ∧ c.IsChain G.Adj ∧ c.Nodup ∧
      G.Adj (c.getLast hce) (c.head hce) := by
  let a := l.take (i + 1)
  let b := (l.drop (i + 1)).reverse
  have ha_len : a.length = i + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - (i + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_head : a.head ha_ne = l[0]'(by omega) := by rw [List.head_eq_getElem_zero]; simp [a]
  have ha_last : a.getLast ha_ne = l[i]'(by omega) := by rw [List.getLast_eq_getElem]; simp [a, ha_len]
  have hb_head : b.head hb_ne = l[l.length - 1]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [b, List.getElem_reverse]; congr 1; omega
  have hb_last : b.getLast hb_ne = l[i + 1]'hi := by
    rw [List.getLast_eq_getElem]; simp [b, List.getElem_reverse, hb_len]
  let c := a ++ b
  have hc_perm : c.Perm l :=
    (List.Perm.append_left a (List.reverse_perm _)).trans (by rw [List.take_append_drop])
  have hce : c ≠ [] := fun e => by
    have : c.length = 0 := by simp [e]
    rw [hc_perm.length_eq] at this; omega
  refine ⟨c, hce, hc_perm.length_eq, ?_, hc_perm.nodup_iff.mpr hnd, ?_⟩
  · exact isChain_append ha_ne hb_ne (isChain_take hc (i + 1))
      (isChain_reverse (isChain_drop hc (i + 1))) (by rw [ha_last, hb_head]; exact h2.symm)
  · have hgl : c.getLast hce = b.getLast hb_ne := List.getLast_append_of_ne_nil (l := a) (l' := b) hce hb_ne
    have hhd : c.head hce = a.head ha_ne := List.head_append_of_ne_nil ha_ne
    rw [hgl, hhd, hb_last, ha_head]
    exact h1.symm

private lemma splice_outside_left {l : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    {w : V} (hw_not : w ∉ l) (j : ℕ) (hj : j + 1 < l.length)
    (hwj : G.Adj w (l[j]'(by omega)))
    (h0j : G.Adj (l[0]'(by omega)) (l[j + 1]'hj)) :
    ∃ l' : List V, l'.length = l.length + 1 ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let a := (l.take (j + 1)).reverse
  let b := l.drop (j + 1)
  have ha_len : a.length = j + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - (j + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_head : a.head ha_ne = l[j]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [a, List.getElem_reverse]; congr 1; omega
  have ha_last : a.getLast ha_ne = l[0]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [a, List.getElem_reverse, ha_len]
  have hb_head : b.head hb_ne = l[j + 1]'hj := by rw [List.head_eq_getElem_zero]; simp [b]
  let m := a ++ b
  have hm_perm : m.Perm l :=
    (List.Perm.append_right b (List.reverse_perm _)).trans (by rw [List.take_append_drop])
  have hm_ne : m ≠ [] := fun e => by
    have : m.length = 0 := by simp [e]; rw [hm_perm.length_eq] at this; omega
  have hm_chain : m.IsChain G.Adj :=
    isChain_append ha_ne hb_ne (isChain_reverse (isChain_take hc (j + 1)))
      (isChain_drop hc (j + 1)) (by rw [ha_last, hb_head]; exact h0j)
  have hm_head : m.head hm_ne = l[j]'(by omega) :=
    (List.head_append_of_ne_nil (l := a) (l' := b) ha_ne).trans ha_head
  refine ⟨w :: m, by simp [hm_perm.length_eq], ?_,
    List.nodup_cons.mpr ⟨fun h => hw_not (hm_perm.subset h), hm_perm.nodup_iff.mpr hnd⟩⟩
  rw [List.isChain_cons]
  exact ⟨fun y hy => by
    rw [List.head?_eq_some_head hm_ne, Option.mem_some_iff] at hy
    rw [← hy, hm_head]; exact hwj, hm_chain⟩

/-! ## Additional Splice & Cycle Constructions -/

private lemma splice_insert_adj {l : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    {w : V} (hw_not : w ∉ l) (j : ℕ) (hj : j + 1 < l.length)
    (hwj : G.Adj w (l[j]'(by omega))) (hwj1 : G.Adj w (l[j + 1]'hj)) :
    ∃ l' : List V, l'.length = l.length + 1 ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let a := l.take (j + 1)
  let b := l.drop (j + 1)
  have ha_len : a.length = j + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - (j + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_last : a.getLast ha_ne = l[j]'(by omega) := by rw [List.getLast_eq_getElem]; simp [a, ha_len]
  have hb_head : b.head hb_ne = l[j + 1]'hj := by rw [List.head_eq_getElem_zero]; simp [b]
  have hwb : (w :: b).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head hb_ne, Option.mem_some_iff] at hy
      rw [← hy, hb_head]; exact hwj1, isChain_drop hc (j + 1)⟩
  let l' := a ++ (w :: b)
  have hperm : l'.Perm (w :: l) := by
    calc a ++ (w :: b) ~ w :: (a ++ b) := List.perm_middle
      _ = w :: l := by rw [List.take_append_drop]
  refine ⟨l', by simp [hperm.length_eq], ?_, hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_not, hnd⟩)⟩
  exact isChain_append ha_ne (List.cons_ne_nil w b) (isChain_take hc (j + 1)) hwb
    (by rw [ha_last, List.head_cons]; exact hwj.symm)

private lemma splice_mid_rev {l : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    {w : V} (hw_not : w ∉ l) (j m : ℕ) (hjm : j < m) (hm : m + 1 < l.length)
    (hwj : G.Adj w (l[j]'(by omega))) (hwm : G.Adj w (l[m]'(by omega)))
    (hcross : G.Adj (l[j + 1]'(by omega)) (l[m + 1]'hm)) :
    ∃ l' : List V, l'.length = l.length + 1 ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let a := l.take (j + 1)
  let mid := (l.drop (j + 1)).take (m - j)
  let b := l.drop (m + 1)
  have hsplit : l = a ++ mid ++ b := by
    have h1 : l = l.take (j + 1) ++ l.drop (j + 1) := (List.take_append_drop (j + 1) l).symm
    have h2 : l.drop (j + 1) = mid ++ (l.drop (j + 1)).drop (m - j) := (List.take_append_drop (m - j) _).symm
    have h3 : (l.drop (j + 1)).drop (m - j) = b := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, h2, h3, List.append_assoc]
  have ha_len : a.length = j + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hmid_len : mid.length = m - j := by simp [mid]; omega
  have hmid_ne : mid ≠ [] := fun e => by simp [e] at hmid_len; omega
  have hb_len : b.length = l.length - (m + 1) := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_last : a.getLast ha_ne = l[j]'(by omega) := by rw [List.getLast_eq_getElem]; simp [a, ha_len]
  have hmid_r_ne : mid.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hmid_ne
  have hmid_r_head : mid.reverse.head hmid_r_ne = l[m]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]
    simp [mid, hmid_len]; congr 1; omega
  have hmid_r_last : mid.reverse.getLast hmid_r_ne = l[j + 1]'(by omega) := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp [mid]
  have hb_head : b.head hb_ne = l[m + 1]'hm := by rw [List.head_eq_getElem_zero]; simp [b]
  have hmid_chain : mid.IsChain G.Adj := isChain_take (isChain_drop hc (j + 1)) (m - j)
  let tail := mid.reverse ++ b
  have htail_ne : tail ≠ [] := List.append_ne_nil_of_left_ne_nil hmid_r_ne b
  have htail_head : tail.head htail_ne = l[m]'(by omega) :=
    (List.head_append_of_ne_nil hmid_r_ne).trans hmid_r_head
  have htail_chain : tail.IsChain G.Adj :=
    isChain_append hmid_r_ne hb_ne (isChain_reverse hmid_chain) (isChain_drop hc (m + 1))
      (by rw [hmid_r_last, hb_head]; exact hcross)
  have hwtail : (w :: tail).IsChain G.Adj := by
    rw [List.isChain_cons]
    exact ⟨fun y hy => by
      rw [List.head?_eq_some_head htail_ne, Option.mem_some_iff] at hy
      rw [← hy, htail_head]; exact hwm, htail_chain⟩
  let l' := a ++ (w :: tail)
  have hperm : l'.Perm (w :: l) := by
    have hp1 : l'.Perm (w :: (a ++ tail)) := List.perm_middle
    have hp2 : (a ++ tail).Perm l := by
      have : a ++ tail = a ++ mid.reverse ++ b := by simp [tail, List.append_assoc]
      rw [this, hsplit]
      exact (List.Perm.append_left a (List.reverse_perm mid)).append_right b
    exact hp1.trans (hp2.cons w)
  refine ⟨l', by simp [hperm.length_eq], ?_, hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hw_not, hnd⟩)⟩
  exact isChain_append ha_ne (List.cons_ne_nil w tail) (isChain_take hc (j + 1)) hwtail
    (by rw [ha_last, List.head_cons]; exact hwj.symm)

private lemma splice_path_replace {l p : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hp_ne : p ≠ []) (hpc : p.IsChain G.Adj) (hpnd : p.Nodup)
    (hdisj : ∀ x ∈ p, x ∉ l)
    (j m : ℕ) (hjm : j < m) (hm : m < l.length) (hgap : m - j ≤ p.length)
    (h1 : G.Adj (l[j]'(by omega)) (p.head hp_ne))
    (h2 : G.Adj (p.getLast hp_ne) (l[m]'hm)) :
    ∃ l' : List V, l.length < l'.length ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let a := l.take (j + 1)
  let b := l.drop m
  have ha_len : a.length = j + 1 := by simp [a]; omega
  have ha_ne : a ≠ [] := fun e => by simp [e] at ha_len
  have hb_len : b.length = l.length - m := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have ha_last : a.getLast ha_ne = l[j]'(by omega) := by rw [List.getLast_eq_getElem]; simp [a, ha_len]
  have hb_head : b.head hb_ne = l[m]'hm := by rw [List.head_eq_getElem_zero]; simp [b]
  let pb := p ++ b
  have hpb_ne : pb ≠ [] := List.append_ne_nil_of_left_ne_nil hp_ne b
  have hpb_head : pb.head hpb_ne = p.head hp_ne := List.head_append_of_ne_nil hp_ne
  have hpb_chain : pb.IsChain G.Adj :=
    isChain_append hp_ne hb_ne hpc (isChain_drop hc m) (by rw [hb_head]; exact h2)
  let l' := a ++ pb
  have hchain : l'.IsChain G.Adj :=
    isChain_append ha_ne hpb_ne (isChain_take hc (j + 1)) hpb_chain (by rw [ha_last, hpb_head]; exact h1)
  have hdisj_ab : ∀ x ∈ a, x ∉ b := by
    intro x hxa hxb
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hxa
    obtain ⟨v, hv, heq⟩ := List.getElem_of_mem hxb
    simp only [a, List.getElem_take] at heq ⊢
    simp only [b, List.getElem_drop] at heq
    have hinj := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨u, by omega⟩) (a₂ := ⟨m + v, by omega⟩) heq.symm
    have := congrArg Fin.val hinj; dsimp at this; omega
  have hnd_ab : (a ++ b).Nodup :=
    List.nodup_append.mpr ⟨hnd.take (j + 1), hnd.drop m, fun x hxa y hyb heq => hdisj_ab x hxa (heq ▸ hyb)⟩
  have hnd' : l'.Nodup := by
    rw [show l' = a ++ p ++ b by simp [l', pb, List.append_assoc]]
    rw [List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hnd.take (j + 1), hpnd, fun x hxa y hyp heq =>
        hdisj y hyp (heq ▸ List.mem_of_mem_take hxa)⟩,
      hnd.drop m, fun x hxap y hyb heq => ?_⟩
    rcases List.mem_append.mp hxap with hxa | hxp
    · exact hdisj_ab x hxa (heq ▸ hyb)
    · exact hdisj x hxp (heq ▸ List.mem_of_mem_drop hyb)
  refine ⟨l', ?_, hchain, hnd'⟩
  have : l'.length = a.length + p.length + b.length := by simp [l', pb, Nat.add_assoc]
  omega

private lemma splice_prefix_replace {l p : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (hp_ne : p ≠ []) (hpc : p.IsChain G.Adj) (hpnd : p.Nodup)
    (hdisj : ∀ x ∈ p, x ∉ l)
    (j : ℕ) (hj : j < l.length) (hjp : j < p.length)
    (hlink : G.Adj (p.getLast hp_ne) (l[j]'hj)) :
    ∃ l' : List V, l.length < l'.length ∧ l'.IsChain G.Adj ∧ l'.Nodup := by
  let b := l.drop j
  have hb_len : b.length = l.length - j := by simp [b]
  have hb_ne : b ≠ [] := fun e => by simp [e] at hb_len; omega
  have hb_head : b.head hb_ne = l[j]'hj := by rw [List.head_eq_getElem_zero]; simp [b]
  refine ⟨p ++ b, by simp [hb_len]; omega,
    isChain_append hp_ne hb_ne hpc (isChain_drop hc j) (by rw [hb_head]; exact hlink),
    List.nodup_append.mpr ⟨hpnd, hnd.drop j, fun x hxp y hyb heq => hdisj x hxp (heq ▸ List.mem_of_mem_drop hyb)⟩⟩

private lemma cycle_of_chord {l : List V} (hc : l.IsChain G.Adj) (hnd : l.Nodup)
    (a b : ℕ) (hab : a + 1 < b) (hb : b < l.length)
    (h0 : G.Adj (l[0]'(by omega)) (l[a + 1]'(by omega)))
    (hk : G.Adj (l[l.length - 1]'(by omega)) (l[b - 1]'(by omega)))
    (hch : G.Adj (l[a]'(by omega)) (l[b]'hb)) :
    ∃ c : List V, ∃ hce : c ≠ [], c.length = l.length ∧ c.IsChain G.Adj ∧ c.Nodup ∧
      G.Adj (c.getLast hce) (c.head hce) := by
  let p1 := (l.take (a + 1)).reverse
  let p2 := (l.drop (a + 1)).take (b - 1 - a)
  let p3 := (l.drop b).reverse
  have hsplit : l = l.take (a + 1) ++ p2 ++ l.drop b := by
    have h1 := (List.take_append_drop (a + 1) l).symm
    have h2 := (List.take_append_drop (b - 1 - a) (l.drop (a + 1))).symm
    have h3 : (l.drop (a + 1)).drop (b - 1 - a) = l.drop b := by rw [List.drop_drop]; congr 1; omega
    rw [h1, h2, h3, List.append_assoc]
  have hp1_len : p1.length = a + 1 := by simp [p1]; omega
  have hp1_ne : p1 ≠ [] := fun e => by simp [e] at hp1_len
  have hp2_len : p2.length = b - 1 - a := by simp [p2]; omega
  have hp2_ne : p2 ≠ [] := fun e => by simp [e] at hp2_len; omega
  have hp3_len : p3.length = l.length - b := by simp [p3]
  have hp3_ne : p3 ≠ [] := fun e => by simp [e] at hp3_len; omega
  have hp1_head : p1.head hp1_ne = l[a]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]; simp [List.length_take]; congr 1; omega
  have hp1_last : p1.getLast hp1_ne = l[0]'(by omega) := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp
  have hp2_head : p2.head hp2_ne = l[a + 1]'(by omega) := by rw [List.head_eq_getElem_zero]; simp [p2]
  have hp2_last : p2.getLast hp2_ne = l[b - 1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp [p2, hp2_len]; congr 1; omega
  have hp3_head : p3.head hp3_ne = l[l.length - 1]'(by omega) := by
    rw [List.head_reverse, List.getLast_eq_getElem]; simp; congr 1; omega
  have hp3_last : p3.getLast hp3_ne = l[b]'hb := by
    rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp
  let p12 := p1 ++ p2
  have hp12_ne : p12 ≠ [] := List.append_ne_nil_of_left_ne_nil hp1_ne p2
  have hp12_head : p12.head hp12_ne = l[a]'(by omega) := (List.head_append_of_ne_nil hp1_ne).trans hp1_head
  have hp12_last : p12.getLast hp12_ne = l[b - 1]'(by omega) :=
    (List.getLast_append_of_ne_nil hp12_ne hp2_ne).trans hp2_last
  have hp12_chain : p12.IsChain G.Adj :=
    isChain_append hp1_ne hp2_ne (isChain_reverse (isChain_take hc (a + 1)))
      (isChain_take (isChain_drop hc (a + 1)) (b - 1 - a)) (by rw [hp1_last, hp2_head]; exact h0)
  let c := p12 ++ p3
  have hc_perm : c.Perm l := by
    have h1 : p12.Perm (l.take (a + 1) ++ p2) := (List.reverse_perm _).append_right p2
    have h2 : c.Perm (l.take (a + 1) ++ p2 ++ l.drop b) := h1.append (List.reverse_perm _)
    rwa [← hsplit] at h2
  have hce : c ≠ [] := List.append_ne_nil_of_left_ne_nil hp12_ne p3
  refine ⟨c, hce, hc_perm.length_eq, ?_, hc_perm.nodup_iff.mpr hnd, ?_⟩
  · exact isChain_append hp12_ne hp3_ne hp12_chain (isChain_reverse (isChain_drop hc b))
      (by rw [hp12_last, hp3_head]; exact hk.symm)
  · rw [List.getLast_append_of_ne_nil hce hp3_ne, List.head_append_of_ne_nil hp12_ne, hp3_last, hp12_head]
    exact hch.symm

/-! ## Independent Set Bound & 2-Connectedness of Vertex-Transitive Graphs -/

private lemma indep_set_bound_and_bipartite [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    (I : Finset V) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) :
    2 * I.card ≤ Fintype.card V ∧
    (2 * I.card = Fintype.card V → ∀ x ∈ Iᶜ, ∀ y ∈ Iᶜ, ¬G.Adj x y) := by
  have hcount : d * I.card = ∑ y ∈ Iᶜ, (G.neighborFinset y ∩ I).card := by
    have h1 : d * I.card = ∑ x ∈ I, (G.neighborFinset x ∩ Iᶜ).card := by
      have hsub : ∀ x ∈ I, G.neighborFinset x ∩ Iᶜ = G.neighborFinset x := by
        intro x hx; ext y
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_compl]
        exact ⟨fun h => h.1, fun h => ⟨h, fun hy => hind x hx y hy h⟩⟩
      rw [Finset.sum_congr rfl (fun x hx => congrArg Finset.card (hsub x hx))]
      have hdeg : ∀ x ∈ I, (G.neighborFinset x).card = d := fun x _ => hreg x
      rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1]
    have hpair1 : ∀ x ∈ I, (G.neighborFinset x ∩ Iᶜ).card = ∑ y ∈ Iᶜ, if G.Adj x y then 1 else 0 := by
      intro x _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hpair2 : ∀ y ∈ Iᶜ, (G.neighborFinset y ∩ I).card = ∑ x ∈ I, if G.Adj x y then 1 else 0 := by
      intro y _
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x; simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl hpair1, Finset.sum_comm, Finset.sum_congr rfl (fun y hy => (hpair2 y hy).symm)]
  have hle_sum : ∑ y ∈ Iᶜ, (G.neighborFinset y ∩ I).card ≤ ∑ y ∈ Iᶜ, (G.neighborFinset y).card :=
    Finset.sum_le_sum fun y _ => Finset.card_le_card Finset.inter_subset_left
  have hsum_deg : ∑ y ∈ Iᶜ, (G.neighborFinset y).card = d * Iᶜ.card := by
    have : ∀ y ∈ Iᶜ, (G.neighborFinset y).card = d := fun y _ => hreg y
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcompl : Iᶜ.card = Fintype.card V - I.card := Finset.card_compl I
  have hI_le : I.card ≤ Fintype.card V := Finset.card_le_univ I
  have hbound : d * I.card ≤ d * Iᶜ.card := by rw [hcount, ← hsum_deg]; exact hle_sum
  have hcard_le : I.card ≤ Iᶜ.card := Nat.le_of_mul_le_mul_left hbound hd
  refine ⟨by omega, fun heq x hx y hy hadj => ?_⟩
  have hI_eq_Ic : I.card = Iᶜ.card := by omega
  have hsum_eq : ∑ z ∈ Iᶜ, (G.neighborFinset z ∩ I).card = ∑ z ∈ Iᶜ, (G.neighborFinset z).card := by
    rw [← hcount, hsum_deg, hI_eq_Ic]
  have hpt : (G.neighborFinset x ∩ I).card = (G.neighborFinset x).card := by
    by_contra hne
    have hlt : (G.neighborFinset x ∩ I).card < (G.neighborFinset x).card :=
      lt_of_le_of_ne (Finset.card_le_card Finset.inter_subset_left) hne
    have hstrict := Finset.sum_lt_sum (fun z _ => Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset z) (s₂ := I)))
      ⟨x, hx, hlt⟩
    omega
  have hsub_eq : G.neighborFinset x ∩ I = G.neighborFinset x :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq hpt.symm)
  have hy_mem : y ∈ G.neighborFinset x ∩ I := by rw [hsub_eq, G.mem_neighborFinset]; exact hadj
  exact (Finset.mem_compl.mp hy) (Finset.mem_inter.mp hy_mem).2

private lemma two_connected (hconn : G.Connected) (hvt : IsVertexTransitive G) (hn3 : 3 ≤ Fintype.card V) :
    ∀ (v : V) (S : Finset V), S.Nonempty → v ∉ S → S ∪ {v} ≠ Finset.univ →
      ∃ x ∈ S, ∃ y ∉ S, y ≠ v ∧ G.Adj x y := by
  by_contra hbad
  push Not at hbad
  let Bad : Finset (V × Finset V) := Finset.univ.filter fun p =>
    p.2.Nonempty ∧ p.1 ∉ p.2 ∧ p.2 ∪ {p.1} ≠ Finset.univ ∧
    ∀ x ∈ p.2, ∀ y ∉ p.2, y ≠ p.1 → ¬G.Adj x y
  have hBad_ne : Bad.Nonempty := by
    obtain ⟨v, S, h1, h2, h3, h4⟩ := hbad
    exact ⟨(v, S), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4⟩⟩
  obtain ⟨⟨v, S⟩, hmem, hmin⟩ := Bad.exists_min_image (fun p => p.2.card) hBad_ne
  obtain ⟨hSne, hvS, hSuniv, hnoedge⟩ := (Finset.mem_filter.mp hmem).2
  let R := Finset.univ \ (S ∪ {v})
  have hRne : R.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hSuniv (Finset.eq_univ_of_subset hemp rfl)
  obtain ⟨u, huS⟩ := hSne
  obtain ⟨f, hf⟩ := hvt v u
  let A := S.image f
  let B := R.image f
  have hAne : A.Nonempty := hSne.image f
  have hBne : B.Nonempty := hRne.image f
  have huA : u ∉ A := by
    intro h; obtain ⟨x, hxS, hfx⟩ := Finset.mem_image.mp h
    have : x = v := f.injective (hfx.trans hf.symm)
    exact hvS (this ▸ hxS)
  have huB : u ∉ B := by
    intro h; obtain ⟨x, hxR, hfx⟩ := Finset.mem_image.mp h
    have : x = v := f.injective (hfx.trans hf.symm)
    rw [this] at hxR; simp [R] at hxR
  have hAB_part : ∀ w : V, w ≠ u → (w ∈ A ↔ w ∉ B) := by
    intro w hwu
    have hfw : f.symm w ≠ v := fun e => hwu (by rw [← hf, ← e, f.apply_symm_apply])
    have hmA : w ∈ A ↔ f.symm w ∈ S := by
      simp only [A, Finset.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ => by rwa [← f.symm_apply_apply x, hfx], fun h => ⟨f.symm w, h, f.apply_symm_apply w⟩⟩
    have hmB : w ∈ B ↔ f.symm w ∈ R := by
      simp only [B, Finset.mem_image]
      exact ⟨fun ⟨x, hx, hfx⟩ => by rwa [← f.symm_apply_apply x, hfx], fun h => ⟨f.symm w, h, f.apply_symm_apply w⟩⟩
    rw [hmA, hmB]; simp [R, hfw]
  have hAB_noedge : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hyR, rfl⟩ := Finset.mem_image.mp hb
    have hxy : G.Adj x y := f.map_rel_iff.mp hadj
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_and, not_or] at hyR
    exact hnoedge x hxS y hyR.1 hyR.2 hxy
  -- Every vertex in R ∪ {v} is reachable from v inside R ∪ {v} (disjoint from u ∈ S)
  have hreach_same : ∀ x ∈ R ∪ {v}, (x ∈ A ↔ v ∈ A) := by
    intro x hx
    have hxv_walk : ∀ {a b : V} (q : G.Walk a b), a ∈ R ∪ {v} → b = v →
        ∃ q' : G.Walk a v, ∀ z ∈ q'.support, z ∈ R ∪ {v} := by
      intro a b q
      induction q with
      | nil => intro ha hb; subst hb; exact ⟨SimpleGraph.Walk.nil, fun z hz => by simpa using ha⟩
      | @cons a c b hac q' ih =>
        intro ha hb
        by_cases hc : c ∈ R ∪ {v}
        · obtain ⟨r, hr⟩ := ih hc hb
          exact ⟨SimpleGraph.Walk.cons hac r, fun z hz => by
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz; exact ha; exact hr z hz⟩
        · -- c ∉ R ∪ {v}, so c ∈ S; hence a cannot be in R (else edge R-S), so a = v!
          have hcS : c ∈ S := by
            simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hc
            tauto
          have hav : a = v := by
            simp only [Finset.mem_union, Finset.mem_singleton] at ha
            rcases ha with haR | rfl
            · exfalso
              simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, true_and, not_or] at haR
              exact hnoedge c hcS a haR.1 haR.2 hac.symm
            · rfl
          subst hav
          exact ⟨SimpleGraph.Walk.nil, fun z hz => by simp at hz; subst hz; exact Finset.mem_union_right R (Finset.mem_singleton_self v)⟩
    obtain ⟨q0⟩ := hconn.preconnected x v
    obtain ⟨q, hq⟩ := hxv_walk q0 hx rfl
    have walk_stay : ∀ {a b : V} (w : G.Walk a b), (∀ z ∈ w.support, z ∈ R ∪ {v}) → (a ∈ A ↔ b ∈ A) := by
      intro a b w hw
      induction w with
      | nil => rfl
      | @cons a c b hac w' ih =>
        have haRv : a ∈ R ∪ {v} := hw a (by simp)
        have hcRv : c ∈ R ∪ {v} := hw c (by simp)
        have hau : a ≠ u := fun e => by
          rw [e] at haRv; simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at haRv
          rcases haRv with ⟨hnot, _⟩ | rfl; exact hnot (Or.inl huS); exact hvS huS
        have hcu : c ≠ u := fun e => by
          rw [e] at hcRv; simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hcRv
          rcases hcRv with ⟨hnot, _⟩ | rfl; exact hnot (Or.inl huS); exact hvS huS
        have step : a ∈ A ↔ c ∈ A := by
          constructor
          · intro haA
            by_contra hcA
            exact hAB_noedge a haA c ((hAB_part c hcu).not.mp hcA) hac
          · intro hcA
            by_contra haA
            exact hAB_noedge c hcA a ((hAB_part a hau).not.mp haA) hac.symm
        exact step.trans (ih fun z hz => hw z (by simp [hz]))
    exact walk_stay q hq
  -- Either R ∪ {v} ⊆ A (so B ⊆ S \ {u}) or R ∪ {v} ⊆ B (so A ⊆ S \ {u})
  have hvu : v ≠ u := fun e => hvS (e ▸ huS)
  by_cases hvA : v ∈ A
  · have hBsub : B ⊆ S.erase u := by
      intro x hxB
      have hxu : x ≠ u := fun e => huB (e ▸ hxB)
      have hx_notA : x ∉ A := fun h => (hAB_part x hxu).mp h hxB
      have hx_notRv : x ∉ R ∪ {v} := fun h => hx_notA ((hreach_same x h).mpr hvA)
      simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hx_notRv
      exact Finset.mem_erase.mpr ⟨hxu, by tauto⟩
    have hB_bad : (u, B) ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBne, huB, ?_, ?_⟩
      · intro huniv
        have hv_in : v ∈ B ∪ {u} := huniv ▸ Finset.mem_univ v
        simp only [Finset.mem_union, Finset.mem_singleton] at hv_in
        rcases hv_in with hvB | hveq
        · exact (hAB_part v hvu).mp hvA hvB
        · exact hvu hveq
      · intro x hxB y hyB hyu hxy
        exact hAB_noedge y ((hAB_part y hyu).mpr hyB) x hxB hxy.symm
    have hle := hmin (u, B) hB_bad
    have hlt : B.card < S.card := lt_of_le_of_lt (Finset.card_le_card hBsub) (Finset.card_erase_lt_of_mem huS)
    dsimp at hle; omega
  · have hAsub : A ⊆ S.erase u := by
      intro x hxA
      have hxu : x ≠ u := fun e => huA (e ▸ hxA)
      have hx_notRv : x ∉ R ∪ {v} := fun h => hvA ((hreach_same x h).mp hxA)
      simp only [R, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and] at hx_notRv
      exact Finset.mem_erase.mpr ⟨hxu, by tauto⟩
    have hA_bad : (u, A) ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAne, huA, ?_, ?_⟩
      · intro huniv
        have hv_in : v ∈ A ∪ {u} := huniv ▸ Finset.mem_univ v
        simp only [Finset.mem_union, Finset.mem_singleton] at hv_in
        rcases hv_in with hvA' | hveq
        · exact hvA hvA'
        · exact hvu hveq
      · intro x hxA y hyA hyu hxy
        exact hAB_noedge x hxA y ((hAB_part y hyu).not.mp hyA) hxy
    have hle := hmin (u, A) hA_bad
    have hlt : A.card < S.card := lt_of_le_of_lt (Finset.card_le_card hAsub) (Finset.card_erase_lt_of_mem huS)
    dsimp at hle; omega

/-! ## Hamiltonian Cycle in m-Regular Vertex-Transitive Graphs on 2m + 1 Vertices -/

private lemma ham_cycle_of_two_mul_add_one [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : IsVertexTransitive G) {m : ℕ}
    (hreg : G.IsRegularOfDegree m) (hm2 : 2 ≤ m) (hcard : Fintype.card V = 2 * m + 1) :
    ∃ c : List V, ∃ hce : c ≠ [], c.length = 2 * m + 1 ∧ c.IsChain G.Adj ∧ c.Nodup ∧
      G.Adj (c.getLast hce) (c.head hce) := by
  obtain ⟨l, hne, hc, hnd, hmax⟩ := exists_longest_path (G := G) hconn.nonempty
  have hlen_ge2 : 2 ≤ l.length := by
    have h0 : 0 < (G.neighborFinset (l.head hne)).card := by
      change 0 < G.degree (l.head hne); rw [hreg]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
    have hwa := ((G.mem_neighborFinset _ _).mp hw).symm
    have hw_in := adj_head_mem_of_longest hne hc hnd hmax hwa
    by_contra hlt2
    have h1 : l.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    cases l with
    | nil => exact hne rfl
    | cons x rest =>
      have : rest = [] := by simpa using h1
      subst this; simp at hw_in; exact hwa.ne hw_in
  have hhead : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
  have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hne
  set k := l.length - 1 with hk_def
  by_cases hclose : G.Adj (l[k]'(by omega)) (l[0]'(by omega))
  · have hfull := cycle_length_eq_card hconn hne hc hnd (by rwa [hlast, hhead]) hmax
    exact ⟨l, hne, by omega, hc, hnd, by rwa [hlast, hhead]⟩
  let A : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i + 1 < l.length then G.Adj (l[0]'(by omega)) (l[i + 1]'hi) else False
  let B : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i < l.length then G.Adj (l[k]'(by omega)) (l[i]'hi) else False
  have hA_card : A.card = m := by
    have hd0 : (G.neighborFinset (l[0]'(by omega))).card = m := hreg _
    rw [← hd0]
    refine Finset.card_bij (fun i hi => l[i + 1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i₁ + 1, h1⟩) (a₂ := ⟨i₂ + 1, h2⟩) heq)
      dsimp at this; omega
    · intro w hw
      have hwa : G.Adj w (l.head hne) := by rw [hhead]; exact ((G.mem_neighborFinset _ _).mp hw).symm
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (adj_head_mem_of_longest hne hc hnd hmax hwa)
      have hj_ne0 : j ≠ 0 := fun h0 => by subst h0; exact hwa.ne (by simp [hhead])
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by congr 1; omega⟩
      simp only [show j - 1 + 1 < l.length by omega, dite_true]
      have : j - 1 + 1 = j := by omega
      simpa [this, hhead] using hwa.symm
  have hB_card : B.card = m := by
    have hdk : (G.neighborFinset (l[k]'(by omega))).card = m := hreg _
    rw [← hdk]
    refine Finset.card_bij (fun i hi => l[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq)
      dsimp at this; exact this
    · intro w hw
      have hwa : G.Adj w (l.getLast hne) := by rw [hlast]; exact ((G.mem_neighborFinset _ _).mp hw).symm
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (adj_last_mem_of_longest hne hc hnd hmax hwa)
      have hj_nek : j ≠ k := fun h0 => by subst h0; exact ((G.mem_neighborFinset _ _).mp hw).ne rfl
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
      simp only [show j < l.length by omega, dite_true]
      exact (G.mem_neighborFinset _ _).mp hw
  by_cases hinter : (A ∩ B).Nonempty
  · obtain ⟨i, hi⟩ := hinter
    have hiA := (Finset.mem_inter.mp hi).1
    have hiB := (Finset.mem_inter.mp hi).2
    have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have h1 : G.Adj (l[0]'(by omega)) (l[i + 1]'(by omega)) := by
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hiA).2
    have h2 : G.Adj (l[k]'(by omega)) (l[i]'(by omega)) := by
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hiB).2
    obtain ⟨c, hce, hclen, hcc, hcnd, hcl⟩ := posa_cycle hne hc hnd i (by omega) h1 h2
    have hfull := cycle_length_eq_card hconn hce hcc hcnd hcl
      (fun l' hc' hnd' => hclen.symm ▸ hmax l' hc' hnd')
    exact ⟨c, hce, by omega, hcc, hcnd, hcl⟩
  have hdisj : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter)
  have hsub : A ∪ B ⊆ Finset.range k := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hk_ge : 2 * m ≤ k := by
    calc 2 * m = A.card + B.card := by rw [hA_card, hB_card]; ring
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub
      _ = k := Finset.card_range k
  have hlen_le : l.length ≤ 2 * m + 1 := hcard ▸ hnd.length_le_card
  have hk_eq : k = 2 * m := by omega
  have hlen_eq : l.length = 2 * m + 1 := by omega
  have hunion : A ∪ B = Finset.range (2 * m) := by
    apply Finset.eq_of_subset_of_card_le (hk_eq ▸ hsub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Finset.card_range]; omega
  -- Case 1: there exists j with 1 ≤ j < 2*m, j-1 ∈ B and j ∈ A -> cycle of length 2*m!
  by_cases hjump : ∃ j : ℕ, 1 ≤ j ∧ j < 2 * m ∧ j - 1 ∈ B ∧ j ∈ A
  · obtain ⟨j, hj1, hjlt, hjm1B, hjA⟩ := hjump
    have h0j1 : G.Adj (l[0]'(by omega)) (l[j + 1]'(by omega)) := by
      simpa [show j + 1 < l.length by omega] using (Finset.mem_filter.mp hjA).2
    have hkj1 : G.Adj (l[k]'(by omega)) (l[j - 1]'(by omega)) := by
      simpa [show j - 1 < l.length by omega] using (Finset.mem_filter.mp hjm1B).2
    -- Cycle c omitting ONLY z = l[j]: l.take j ++ (l.drop (j+1)).reverse
    let p1 := l.take j
    let p2 := (l.drop (j + 1)).reverse
    have hp1_len : p1.length = j := by simp [p1]; omega
    have hp1_ne : p1 ≠ [] := fun e => by simp [e] at hp1_len; omega
    have hp2_len : p2.length = l.length - (j + 1) := by simp [p2]
    have hp2_ne : p2 ≠ [] := fun e => by simp [e] at hp2_len; omega
    have hp1_head : p1.head hp1_ne = l[0]'(by omega) := by rw [List.head_eq_getElem_zero]; simp [p1]
    have hp1_last : p1.getLast hp1_ne = l[j - 1]'(by omega) := by rw [List.getLast_eq_getElem]; simp [p1, hp1_len]
    have hp2_head : p2.head hp2_ne = l[k]'(by omega) := by
      rw [List.head_reverse, List.getLast_eq_getElem]; simp; congr 1; omega
    have hp2_last : p2.getLast hp2_ne = l[j + 1]'(by omega) := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp
    let c := p1 ++ p2
    let z := l[j]'(by omega)
    have hsplit_z : l = p1 ++ (z :: l.drop (j + 1)) := by
      have h1 := (List.take_append_drop j l).symm
      have h2 : l.drop j = z :: l.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      rw [h1, h2]
    have hperm_zc : (z :: c).Perm l := by
      have h1 : (z :: c).Perm (p1 ++ (z :: p2)) := List.perm_middle.symm
      have h2 : (p1 ++ (z :: p2)).Perm (p1 ++ (z :: l.drop (j + 1))) :=
        List.Perm.append_left p1 ((List.reverse_perm _).cons z)
      exact h1.trans (h2.trans (by rw [← hsplit_z]))
    have hc_nd_z : (z :: c).Nodup := hperm_zc.nodup_iff.mpr hnd
    have hz_not_c : z ∉ c := (List.nodup_cons.mp hc_nd_z).1
    have hc_nd : c.Nodup := (List.nodup_cons.mp hc_nd_z).2
    have hc_len : c.length = 2 * m := by
      have := hperm_zc.length_eq; simp at this; omega
    have hc_ne : c ≠ [] := fun e => by simp [e] at hc_len; omega
    have hc_chain : c.IsChain G.Adj :=
      isChain_append hp1_ne hp2_ne (isChain_take hc j) (isChain_reverse (isChain_drop hc (j + 1)))
        (by rw [hp1_last, hp2_head]; exact hkj1.symm)
    have hc_close : G.Adj (c.getLast hc_ne) (c.head hc_ne) := by
      rw [List.getLast_append_of_ne_nil hc_ne hp2_ne, List.head_append_of_ne_nil hp1_ne, hp2_last, hp1_head]
      exact h0j1.symm
    -- Every neighbor of z lies on c
    have hz_nbr_c : ∀ u ∈ G.neighborFinset z, u ∈ c := by
      intro u hu
      have hmem_l : u ∈ l := by
        have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card (by rw [List.toFinset_card_of_nodup hnd, hlen_eq, hcard])
        exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ u)
      have hzc : u ∈ z :: c := hperm_zc.symm.subset hmem_l
      rcases List.mem_cons.mp hzc with rfl | huc
      · exact absurd ((G.mem_neighborFinset _ _).mp hu) (G.loopless.irrefl z)
      · exact huc
    -- Helper: cyclic index successor on c
    let nxt (i : ℕ) : ℕ := (i + 1) % (2 * m)
    have hcadj_nxt : ∀ i (hi : i < 2 * m), G.Adj (c[i]'(by omega)) (c[nxt i]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega))) := by
      intro i hi
      by_cases hil : i + 1 < 2 * m
      · have hne_mod : nxt i = i + 1 := Nat.mod_eq_of_lt hil
        simp only [hne_mod]
        exact List.isChain_iff_getElem.mp hc_chain i (by omega)
      · have hi_eq : i = 2 * m - 1 := by omega
        have hmod : nxt i = 0 := by simp [nxt, hi_eq, show 2 * m - 1 + 1 = 2 * m by omega]
        simp only [hmod]
        have hgl : c.getLast hc_ne = c[i]'(by omega) := by rw [List.getLast_eq_getElem]; congr 1; omega
        have hhd : c.head hc_ne = c[0]'(by omega) := List.head_eq_getElem_zero hc_ne
        rw [← hgl, ← hhd]; exact hc_close
    -- Helper: rotate cycle c to start at index r
    have rot_cycle : ∀ r (hr : r < 2 * m),
        let rc := c.drop r ++ c.take r
        ∃ hrc : rc ≠ [], rc.length = 2 * m ∧ rc.IsChain G.Adj ∧ rc.Nodup ∧
          rc.Perm c ∧ G.Adj (rc.getLast hrc) (rc.head hrc) ∧
          ∀ t (ht : t < 2 * m), rc[t]'(by simp [rc, hc_len]; omega) = c[(r + t) % (2 * m)]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) := by
      intro r hr
      let rc := c.drop r ++ c.take r
      have hperm : rc.Perm c := List.perm_append_comm.trans (by rw [List.take_append_drop])
      have hrclen : rc.length = 2 * m := hperm.length_eq.trans hc_len
      have hrc_ne : rc ≠ [] := fun e => by simp [e] at hrclen; omega
      have hrc_chain : rc.IsChain G.Adj := by
        by_cases hr0 : r = 0
        · simp [rc, hr0, hc_chain]
        · have ha_ne : c.drop r ≠ [] := fun e => by have := congrArg List.length e; simp [hc_len] at this; omega
          have hb_ne : c.take r ≠ [] := fun e => by have := congrArg List.length e; simp [hc_len] at this; omega
          have ha_last : (c.drop r).getLast ha_ne = c.getLast hc_ne := by
            rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [hc_len]; congr 1; omega
          have hb_head : (c.take r).head hb_ne = c.head hc_ne := by
            rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
          exact isChain_append ha_ne hb_ne (isChain_drop hc_chain r) (isChain_take hc_chain r) (by rw [ha_last, hb_head]; exact hc_close)
      have hrc_close : G.Adj (rc.getLast hrc_ne) (rc.head hrc_ne) := by
        by_cases hr0 : r = 0
        · have heq : rc = c := by simp [rc, hr0]
          subst heq; exact hc_close
        · have ha_ne : c.drop r ≠ [] := fun e => by have := congrArg List.length e; simp [hc_len] at this; omega
          have hb_ne : c.take r ≠ [] := fun e => by have := congrArg List.length e; simp [hc_len] at this; omega
          have hgl : rc.getLast hrc_ne = c[r - 1]'(by omega) := by
            rw [List.getLast_append_of_ne_nil hrc_ne hb_ne, List.getLast_eq_getElem]; simp [hc_len]; congr 1; omega
          have hhd : rc.head hrc_ne = c[r]'(by omega) := by
            rw [List.head_append_of_ne_nil ha_ne, List.head_eq_getElem_zero]; simp
          rw [hgl, hhd]
          have h1 := List.isChain_iff_getElem.mp hc_chain (r - 1) (by omega)
          have hidx : c[r - 1 + 1]'(by omega) = c[r]'(by omega) := by congr 1; omega
          rwa [hidx] at h1
      refine ⟨hrc_ne, hrclen, hrc_chain, hperm.nodup_iff.mpr hc_nd, hperm, hrc_close, fun t ht => ?_⟩
      by_cases hrt : r + t < 2 * m
      · have h1 : t < (c.drop r).length := by simp [hc_len]; omega
        rw [List.getElem_append_left h1, List.getElem_drop, Nat.mod_eq_of_lt hrt]
      · have h1 : ¬(t < (c.drop r).length) := by simp [hc_len]; omega
        rw [List.getElem_append_right (by omega), List.getElem_take]
        congr 1; simp [hc_len]
        have : r + t = (r + t - 2 * m) + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    -- If z is adjacent to c[i] and c[nxt i], insert z into rotated cycle -> Hamiltonian cycle!
    by_cases hconsec : ∃ i, ∃ hi : i < 2 * m, G.Adj z (c[i]'(by omega)) ∧ G.Adj z (c[nxt i]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)))
    · obtain ⟨i, hi, hzi, hzin⟩ := hconsec
      obtain ⟨hrc_ne, hrclen, hrc_chain, hrc_nd, hrc_perm, hrc_close, hrc_get⟩ := rot_cycle (nxt i) (Nat.mod_lt _ (by omega))
      let rc := c.drop (nxt i) ++ c.take (nxt i)
      have hrc0 : rc[0]'(by omega) = c[nxt i]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) := by
        simpa [Nat.mod_eq_of_lt (Nat.mod_lt (i + 1) (by omega : 0 < 2 * m))] using hrc_get 0 (by omega)
      have hrc_last : rc[2 * m - 1]'(by omega) = c[i]'(by omega) := by
        have hmod : (nxt i + (2 * m - 1)) % (2 * m) = i := by
          dsimp [nxt]
          rw [Nat.mod_add_mod]
          have : i + 1 + (2 * m - 1) = i + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        simpa [hmod] using hrc_get (2 * m - 1) (by omega)
      refine ⟨z :: rc, List.cons_ne_nil z rc, by simp [hrclen], ?_,
        List.nodup_cons.mpr ⟨fun h => hz_not_c (hrc_perm.subset h), hrc_nd⟩, ?_⟩
      · rw [List.isChain_cons]
        exact ⟨fun y hy => by
          rw [List.head?_eq_some_head hrc_ne, Option.mem_some_iff] at hy
          rw [← hy, List.head_eq_getElem_zero, hrc0]; exact hzin, hrc_chain⟩
      · rw [List.getLast_cons hrc_ne, List.head_cons, List.getLast_eq_getElem]
        have : rc[rc.length - 1]'(by omega) = c[i]'(by omega) := by
          have hidx : rc[rc.length - 1]'(by omega) = rc[2 * m - 1]'(by omega) := by congr 1; omega
          rw [hidx, hrc_last]
        rw [this]; exact hzi.symm
    -- If z ~ c[i], z ~ c[j] (i ≠ j), and c[nxt i] ~ c[nxt j], splice into a Hamiltonian cycle!
    by_cases hchord : ∃ i j, ∃ hi : i < 2 * m, ∃ hj : j < 2 * m, i ≠ j ∧
        G.Adj z (c[i]'(by omega)) ∧ G.Adj z (c[j]'(by omega)) ∧
        G.Adj (c[nxt i]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega))) (c[nxt j]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)))
    · obtain ⟨i, j, hi, hj, hij, hzi, hzj, hch⟩ := hchord
      obtain ⟨hrc_ne, hrclen, hrc_chain, hrc_nd, hrc_perm, hrc_close, hrc_get⟩ := rot_cycle i hi
      let rc := c.drop i ++ c.take i
      let p := (j + 2 * m - i) % (2 * m)
      have hp_lt : p < 2 * m := Nat.mod_lt _ (by omega)
      have hp_pos : 0 < p := by
        by_contra h0
        have hp0 : p = 0 := by omega
        have : (i + p) % (2 * m) = j := by
          dsimp [p]; rw [Nat.add_mod_mod]
          have : i + (j + 2 * m - i) = j + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
        rw [hp0, Nat.add_zero, Nat.mod_eq_of_lt hi] at this
        exact hij this
      have hip : (i + p) % (2 * m) = j := by
        dsimp [p]; rw [Nat.add_mod_mod]
        have : i + (j + 2 * m - i) = j + 2 * m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      have hrc0 : rc[0]'(by omega) = c[i]'(by omega) := by simpa [Nat.mod_eq_of_lt hi] using hrc_get 0 (by omega)
      have hrc1 : rc[1]'(by omega) = c[nxt i]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) := hrc_get 1 (by omega)
      have hrcp : rc[p]'(by omega) = c[j]'(by omega) := by simpa [hip] using hrc_get p hp_lt
      have hp_ne_last : p ≠ 2 * m - 1 := by
        intro hlast_p
        have hj_prev : nxt j = i := by
          dsimp [nxt]
          have : (j + 1) % (2 * m) = (i + p + 1) % (2 * m) := by rw [← Nat.mod_add_mod, hip]
          rw [this, hlast_p]
          have : i + (2 * m - 1) + 1 = i + 2 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        exact hconsec ⟨j, hj, hzj, by simpa [hj_prev] using hzi⟩
      have hp1_lt : p + 1 < 2 * m := by omega
      have hrcp1 : rc[p + 1]'(by omega) = c[nxt j]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) := by
        have hmod : (i + (p + 1)) % (2 * m) = nxt j := by
          dsimp [nxt]; rw [← Nat.add_assoc, ← Nat.mod_add_mod, hip]
        simpa [hmod] using hrc_get (p + 1) hp1_lt
      have hp_ne1 : p ≠ 1 := by
        intro hp1
        have : j = nxt i := by rw [← hip, hp1]; rfl
        exact hconsec ⟨i, hi, hzi, by simpa [← this] using hzj⟩
      -- Cycle: [z] ++ (rc.drop 1 |>.take p).reverse ++ rc.drop (p+1) ++ [rc[0]]
      let s1 := ((rc.drop 1).take p).reverse
      let s2 := rc.drop (p + 1)
      have hs1_len : s1.length = p := by simp [s1, hrclen]; omega
      have hs1_ne : s1 ≠ [] := fun e => by simp [e] at hs1_len; omega
      have hs2_len : s2.length = 2 * m - (p + 1) := by simp [s2, hrclen]
      have hs2_ne : s2 ≠ [] := fun e => by simp [e] at hs2_len; omega
      have hs1_head : s1.head hs1_ne = rc[p]'(by omega) := by
        rw [List.head_reverse, List.getLast_eq_getElem]; simp [List.length_take, hrclen]; congr 1; omega
      have hs1_last : s1.getLast hs1_ne = rc[1]'(by omega) := by
        rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp
      have hs2_head : s2.head hs2_ne = rc[p + 1]'(by omega) := by rw [List.head_eq_getElem_zero]; simp [s2]
      have hs2_last : s2.getLast hs2_ne = rc.getLast hrc_ne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [s2, hrclen]; congr 1; omega
      let mid := s1 ++ s2
      have hmid_ne : mid ≠ [] := List.append_ne_nil_of_left_ne_nil hs1_ne s2
      have hmid_head : mid.head hmid_ne = rc[p]'(by omega) := (List.head_append_of_ne_nil hs1_ne).trans hs1_head
      have hmid_last : mid.getLast hmid_ne = rc.getLast hrc_ne := (List.getLast_append_of_ne_nil hmid_ne hs2_ne).trans hs2_last
      have hmid_chain : mid.IsChain G.Adj :=
        isChain_append hs1_ne hs2_ne (isChain_reverse (isChain_take (isChain_drop hrc_chain 1) p))
          (isChain_drop hrc_chain (p + 1)) (by rw [hs1_last, hs2_head, hrc1, hrcp1]; exact hch)
      let body := mid ++ [rc[0]'(by omega)]
      have hbody_ne : body ≠ [] := List.append_ne_nil_of_left_ne_nil hmid_ne _
      have hbody_head : body.head hbody_ne = rc[p]'(by omega) := (List.head_append_of_ne_nil hmid_ne).trans hmid_head
      have hbody_last : body.getLast hbody_ne = rc[0]'(by omega) := List.getLast_append_singleton
      have hbody_chain : body.IsChain G.Adj :=
        isChain_append hmid_ne (List.cons_ne_nil _ []) hmid_chain (List.isChain_singleton _)
          (by rw [hmid_last, List.head_cons, ← List.head_eq_getElem_zero hrc_ne]; exact hrc_close)
      have hrc_split : rc = [rc[0]'(by omega)] ++ ((rc.drop 1).take p ++ s2) := by
        have h1 : rc = rc.take 1 ++ rc.drop 1 := (List.take_append_drop 1 rc).symm
        have htk : rc.take 1 = [rc[0]'(by omega)] := by
          cases hrc_eq : rc with
          | nil => exact absurd hrc_eq hrc_ne
          | cons x xs => simp
        have h2 : rc.drop 1 = (rc.drop 1).take p ++ (rc.drop 1).drop p := (List.take_append_drop p _).symm
        have h3 : (rc.drop 1).drop p = s2 := by rw [List.drop_drop]; congr 1; omega
        rw [h1, htk, h2, h3]
      have hbody_perm : body.Perm rc := by
        have h1 : body.Perm ([rc[0]'(by omega)] ++ mid) := List.perm_append_comm
        have h2 : mid.Perm ((rc.drop 1).take p ++ s2) := (List.reverse_perm _).append_right s2
        exact h1.trans ((List.Perm.append_left _ h2).trans (by rw [← hrc_split]))
      refine ⟨z :: body, List.cons_ne_nil z body, by simp [hbody_perm.length_eq, hrclen], ?_,
        List.nodup_cons.mpr ⟨fun h => hz_not_c (hrc_perm.subset (hbody_perm.subset h)), hbody_perm.nodup_iff.mpr hrc_nd⟩, ?_⟩
      · rw [List.isChain_cons]
        exact ⟨fun y hy => by
          rw [List.head?_eq_some_head hbody_ne, Option.mem_some_iff] at hy
          rw [← hy, hbody_head, hrcp]; exact hzj, hbody_chain⟩
      · rw [List.getLast_cons hbody_ne, List.head_cons, hbody_last, hrc0]; exact hzi.symm
    -- Otherwise I = {z} ∪ {c[nxt i] : z ~ c[i]} is an independent set of size m + 1 -> contradiction!
    exfalso
    let S_idx : Finset ℕ := (Finset.range (2 * m)).filter fun i =>
      if hi : i < 2 * m then G.Adj z (c[i]'(by omega)) else False
    have hS_card : S_idx.card = m := by
      have hdz : (G.neighborFinset z).card = m := hreg z
      rw [← hdz]
      refine Finset.card_bij (fun i hi => c[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
      · intro i hi
        have hilt : i < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [G.mem_neighborFinset]
        simpa [hilt] using (Finset.mem_filter.mp hi).2
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ < c.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
        have h2 : i₂ < c.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hc_nd (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq)
        dsimp at this; exact this
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hz_nbr_c u hu)
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
        simp only [show i < 2 * m by omega, dite_true]
        exact (G.mem_neighborFinset _ _).mp hu
    let Inxt : Finset V := S_idx.attach.image fun x =>
      c[nxt x.1]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega))
    have hInxt_card : Inxt.card = m := by
      rw [Finset.card_image_of_injective, Finset.card_attach, hS_card]
      intro x y hxy
      have h1 : nxt x.1 < c.length := by rw [hc_len]; exact Nat.mod_lt _ (by omega)
      have h2 : nxt y.1 < c.length := by rw [hc_len]; exact Nat.mod_lt _ (by omega)
      have heq := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hc_nd (a₁ := ⟨nxt x.1, h1⟩) (a₂ := ⟨nxt y.1, h2⟩) hxy)
      dsimp at heq
      have hxlt : x.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp x.2).1
      have hylt : y.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp y.2).1
      apply Subtype.ext
      dsimp [nxt] at heq
      by_cases hx1 : x.1 + 1 < 2 * m <;> by_cases hy1 : y.1 + 1 < 2 * m
      · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at heq; omega
      · have hy_eq : y.1 + 1 = 2 * m := by omega
        rw [Nat.mod_eq_of_lt hx1, hy_eq, Nat.mod_self] at heq; omega
      · have hx_eq : x.1 + 1 = 2 * m := by omega
        rw [hx_eq, Nat.mod_self, Nat.mod_eq_of_lt hy1] at heq; omega
      · omega
    let I : Finset V := insert z Inxt
    have hz_not_Inxt : z ∉ Inxt := by
      intro h; obtain ⟨x, _, hxc⟩ := Finset.mem_image.mp h
      exact hz_not_c (hxc ▸ List.getElem_mem _)
    have hI_card : I.card = m + 1 := by rw [Finset.card_insert_of_notMem hz_not_Inxt, hInxt_card]
    have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y := by
      intro x hx y hy hadj
      simp only [I, Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact G.loopless.irrefl _ hadj
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
        have ha_lt : a.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp a.2).1
        have hza : G.Adj z (c[a.1]'(by omega)) := by simpa [ha_lt] using (Finset.mem_filter.mp a.2).2
        exact hconsec ⟨a.1, ha_lt, hza, hadj⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        have ha_lt : a.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp a.2).1
        have hza : G.Adj z (c[a.1]'(by omega)) := by simpa [ha_lt] using (Finset.mem_filter.mp a.2).2
        exact hconsec ⟨a.1, ha_lt, hza, hadj.symm⟩
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
        have ha_lt : a.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp a.2).1
        have hb_lt : b.1 < 2 * m := Finset.mem_range.mp (Finset.mem_filter.mp b.2).1
        have hab : a.1 ≠ b.1 := fun e => by
          have : c[nxt a.1]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) =
                 c[nxt b.1]'(by rw [hc_len]; exact Nat.mod_lt _ (by omega)) := by congr 1; simp [nxt, e]
          exact G.loopless.irrefl _ (this ▸ hadj)
        have hza : G.Adj z (c[a.1]'(by omega)) := by simpa [ha_lt] using (Finset.mem_filter.mp a.2).2
        have hzb : G.Adj z (c[b.1]'(by omega)) := by simpa [hb_lt] using (Finset.mem_filter.mp b.2).2
        exact hchord ⟨a.1, b.1, ha_lt, hb_lt, hab, hza, hzb, hadj⟩
    have hbd := (indep_set_bound_and_bipartite hreg (by omega) I hI_ind).1
    omega
  -- Case 2: no j has j-1 ∈ B ∧ j ∈ A -> A = range m, B = [m, 2m) -> 2-connected gives cross edge -> Hamiltonian cycle!
  push Not at hjump
  have hB_up : ∀ i : ℕ, i < 2 * m → i ∈ B → ∀ j : ℕ, i ≤ j → j < 2 * m → j ∈ B := by
    intro i hi hiB j hij hj
    induction j with
    | zero => have : i = 0 := by omega; subst this; exact hiB
    | succ t ih =>
      by_cases hit : i ≤ t
      · have htB := ih hit (by omega)
        have ht1_u : t + 1 ∈ A ∪ B := hunion ▸ Finset.mem_range.mpr hj
        rcases Finset.mem_union.mp ht1_u with ht1A | ht1B
        · exact absurd ht1A (hjump (t + 1) (by omega) hj htB)
        · exact ht1B
      · have : t + 1 = i := by omega
        subst this; exact hiB
  have hA_eq : ∀ i : ℕ, i < m → i ∈ A := by
    intro i hi
    by_contra hiA
    have hiB : i ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_range.mpr (by omega))).resolve_left hiA
    have hsubB : Finset.Ico i (2 * m) ⊆ B := fun j hj =>
      hB_up i (by omega) hiB j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
    have hle := Finset.card_le_card hsubB
    rw [Nat.card_Ico, hB_card] at hle; omega
  have hB_eq : ∀ i : ℕ, m ≤ i → i < 2 * m → i ∈ B := by
    intro i him hilt
    by_contra hiB
    have hsubA : Finset.range m ⊆ A := fun j hj => hA_eq j (Finset.mem_range.mp hj)
    have hA_full : A = Finset.range m :=
      (Finset.eq_of_subset_of_card_le hsubA (by rw [Finset.card_range, hA_card])).symm
    have hiA : i ∈ A := (Finset.mem_union.mp (hunion ▸ Finset.mem_range.mpr hilt)).resolve_right hiB
    rw [hA_full, Finset.mem_range] at hiA; omega
  -- Apply two_connected at v = l[m] with S = {l[0], ..., l[m-1]}
  let S : Finset V := (l.take m).toFinset
  have hSne : S.Nonempty := ⟨l[0]'(by omega), List.mem_toFinset.mpr (by
    have h0 : 0 < (l.take m).length := by simp [hlen_eq]; omega
    have := List.getElem_mem h0; simpa using this)⟩
  have hvm_notS : l[m]'(by omega) ∉ S := by
    intro hm
    obtain ⟨u, hu, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    simp only [List.length_take, hlen_eq] at hu
    simp only [List.getElem_take] at heq
    have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨u, by omega⟩) (a₂ := ⟨m, by omega⟩) heq)
    dsimp at this; omega
  have hSuniv : S ∪ {l[m]'(by omega)} ≠ Finset.univ := by
    intro huniv
    have hcard_le : (S ∪ {l[m]'(by omega)}).card ≤ m + 1 := by
      calc (S ∪ {l[m]'(by omega)}).card ≤ S.card + 1 := Finset.card_union_le _ _
        _ ≤ (l.take m).length + 1 := Nat.add_le_add_right (List.toFinset_card_le _) 1
        _ ≤ m + 1 := by simp [hlen_eq]; omega
    rw [huniv, Finset.card_univ, hcard] at hcard_le; omega
  obtain ⟨x, hxS, y, hyS, hym, hxy⟩ := two_connected hconn hvt (by omega) (l[m]'(by omega)) S hSne hvm_notS hSuniv
  have hmem_l : ∀ w : V, w ∈ l := by
    have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card (by rw [List.toFinset_card_of_nodup hnd, hlen_eq, hcard])
    intro w; exact List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w)
  obtain ⟨a, ha_lt, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxS)
  simp only [List.length_take, hlen_eq] at ha_lt
  have ha_m : a < m := by omega
  have hx_eq : (l.take m)[a]'(by simp [hlen_eq]; omega) = l[a]'(by omega) := List.getElem_take
  rw [hx_eq] at hxy
  obtain ⟨b, hb_lt, rfl⟩ := List.getElem_of_mem (hmem_l y)
  have hb_gt_m : m < b := by
    by_contra hle
    by_cases hbm : b = m
    · subst hbm; exact hym rfl
    · apply hyS
      rw [List.mem_toFinset]
      have hblt : b < (l.take m).length := by simp [hlen_eq]; omega
      have := List.getElem_mem hblt
      simpa using this
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    subst ha0
    have hb1_A : b - 1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simp only [show b - 1 + 1 < l.length by omega, dite_true]
      have hidx : l[b - 1 + 1]'(by omega) = l[b]'hb_lt := by congr 1; omega
      rw [hidx]; exact hxy⟩
    have hb1_B : b - 1 ∈ B := hB_eq (b - 1) (by omega) (by omega)
    exact Finset.disjoint_left.mp hdisj hb1_A hb1_B
  have hb_lt_k : b < k := by
    by_contra hge
    have hbk : b = k := by omega
    subst hbk
    have ha_B : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simp only [show a < l.length by omega, dite_true]; exact hxy.symm⟩
    have ha_A : a ∈ A := hA_eq a ha_m
    exact Finset.disjoint_left.mp hdisj ha_A ha_B
  have h0a1 : G.Adj (l[0]'(by omega)) (l[a + 1]'(by omega)) := by
    simpa [show a + 1 < l.length by omega] using (Finset.mem_filter.mp (hA_eq a ha_m)).2
  have hkb1 : G.Adj (l[k]'(by omega)) (l[b - 1]'(by omega)) := by
    simpa [show b - 1 < l.length by omega] using (Finset.mem_filter.mp (hB_eq (b - 1) (by omega) (by omega))).2
  obtain ⟨c, hce, hclen, hcc, hcnd, hcl⟩ := cycle_of_chord hc hnd a b (by omega) hb_lt h0a1 hkb1 hxy
  exact ⟨c, hce, by omega, hcc, hcnd, hcl⟩

/-! ## Twin-Class Blowup Reduction (t = 4) -/

private lemma ham_of_three_twins [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : IsVertexTransitive G) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd3 : 3 ≤ d) (hcard : Fintype.card V = 2 * d + 4)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNb : G.neighborFinset b = G.neighborFinset a)
    (hNc : G.neighborFinset c = G.neighborFinset a) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  let tc (x : V) : Finset V := Finset.univ.filter fun y => G.neighborFinset y = G.neighborFinset x
  have htc_mem : ∀ x, x ∈ tc x := fun x => Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have htc_eq : ∀ x y, G.neighborFinset y = G.neighborFinset x → tc y = tc x := by
    intro x y hxy; ext z; simp [tc, hxy]
  have htc_map : ∀ (f : G ≃g G) (x : V), (tc x).image f = tc (f x) := by
    intro f x; ext w
    simp only [Finset.mem_image, tc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      ext u; simp only [SimpleGraph.mem_neighborFinset]
      have h1 : G.Adj (f z) u ↔ G.Adj z (f.symm u) := by simpa [f.apply_symm_apply] using f.map_rel_iff (a := z) (b := f.symm u)
      have h2 : G.Adj (f x) u ↔ G.Adj x (f.symm u) := by simpa [f.apply_symm_apply] using f.map_rel_iff (a := x) (b := f.symm u)
      rw [h1, h2]; simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hz (f.symm u)
    · intro hw
      refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
      ext u; simp only [SimpleGraph.mem_neighborFinset]
      have h1 : G.Adj (f.symm w) u ↔ G.Adj w (f u) := by simpa [f.apply_symm_apply] using f.symm.map_rel_iff (a := w) (b := f u)
      have h2 : G.Adj x u ↔ G.Adj (f x) (f u) := f.map_rel_iff.symm
      rw [h1, h2]; simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hw (f u)
  have htc_card : ∀ x y, (tc x).card = (tc y).card := by
    intro x y; obtain ⟨f, hf⟩ := hvt x y
    rw [← hf, ← htc_map f x, Finset.card_image_of_injective _ f.injective]
  let t := (tc a).card
  have ht_ge3 : 3 ≤ t := by
    have hsub : ({a, b, c} : Finset V) ⊆ tc a := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [tc, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl; rfl; exact hNb; exact hNc
    have h3 : ({a, b, c} : Finset V).card = 3 := by simp [Finset.card_insert_of_notMem, hab, hac, hbc]
    exact h3 ▸ Finset.card_le_card hsub
  have hdvd_of_closed : ∀ S : Finset V,
      (∀ x ∈ S, ∀ y, G.neighborFinset y = G.neighborFinset x → y ∈ S) →
      S.card = (S.image tc).card * t := by
    intro S hclosed
    let P := S.image tc
    have hunion : S = P.biUnion id := by
      ext x; constructor
      · intro hx; exact Finset.mem_biUnion.mpr ⟨tc x, Finset.mem_image_of_mem tc hx, htc_mem x⟩
      · intro hx
        obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hC
        exact hclosed z hzS x (Finset.mem_filter.mp hxC).2
    have hdisj : (P : Set (Finset V)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
      rw [← htc_eq x₁ z (Finset.mem_filter.mp hz₁).2, htc_eq x₂ z (Finset.mem_filter.mp hz₂).2]
    rw [hunion, Finset.card_biUnion hdisj]
    have hc : ∀ C ∈ P, C.card = t := fun C hC => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC; exact htc_card x a
    simp only [id_eq]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul, ← hunion]
  let P : Finset (Finset V) := Finset.univ.image tc
  have hP_card_mul : Fintype.card V = P.card * t := by
    simpa [Finset.card_univ] using hdvd_of_closed Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  have htdvd_d : t ∣ d := by
    have h := hdvd_of_closed (G.neighborFinset a) (fun x hx y hxy => by
      rw [G.mem_neighborFinset] at hx ⊢
      have := Finset.ext_iff.mp hxy a
      simp only [SimpleGraph.mem_neighborFinset] at this
      exact (this.mpr hx.symm).symm)
    have ha_deg : (G.neighborFinset a).card = d := hreg a
    rw [ha_deg] at h; exact ⟨_, by rw [h, mul_comm]⟩
  have ht_eq4 : t = 4 := by
    have htdvd_n : t ∣ 2 * d + 4 := ⟨P.card, by rw [← hcard, hP_card_mul, mul_comm]⟩
    have htdvd_4 : t ∣ 4 := (Nat.dvd_add_right (dvd_mul_of_dvd_right htdvd_d 2)).mp htdvd_n
    have hle4 : t ≤ 4 := Nat.le_of_dvd (by decide) htdvd_4
    have hne3 : t ≠ 3 := fun e => by rw [e] at htdvd_4; norm_num at htdvd_4
    omega
  obtain ⟨m, hm_eq⟩ := htdvd_d
  rw [ht_eq4] at hm_eq
  have hm_pos : 1 ≤ m := by omega
  have hP_card : P.card = 2 * m + 1 := by
    rw [ht_eq4] at hP_card_mul; omega
  -- Define quotient graph H on ↥P
  have hC_ne : ∀ C : ↥P, C.1.Nonempty := fun C => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp C.2
    exact ⟨x, hx ▸ htc_mem x⟩
  have hC_adj_equiv : ∀ (C₁ C₂ : ↥P), ∀ x₁ ∈ C₁.1, ∀ x₂ ∈ C₁.1, ∀ y₁ ∈ C₂.1, ∀ y₂ ∈ C₂.1,
      (G.Adj x₁ y₁ ↔ G.Adj x₂ y₂) := by
    intro C₁ C₂ x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
    obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp C₁.2
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp C₂.2
    rw [← hu₁] at hx₁ hx₂; rw [← hu₂] at hy₁ hy₂
    have hN1 : G.neighborFinset x₁ = G.neighborFinset x₂ :=
      (Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm
    have hN2 : G.neighborFinset y₁ = G.neighborFinset y₂ :=
      (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    have s1 : G.Adj x₁ y₁ ↔ G.Adj x₂ y₁ := by
      simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hN1 y₁
    have s2 : G.Adj x₂ y₁ ↔ G.Adj x₂ y₂ := by
      rw [G.adj_comm x₂ y₁, G.adj_comm x₂ y₂]
      simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hN2 x₂
    exact s1.trans s2
  let H : SimpleGraph ↥P := {
    Adj := fun C₁ C₂ => ∃ x ∈ C₁.1, ∃ y ∈ C₂.1, G.Adj x y
    symm := fun C₁ C₂ ⟨x, hx, y, hy, hxy⟩ => ⟨y, hy, x, hx, hxy.symm⟩
    loopless := fun C ⟨x, hx, y, hy, hxy⟩ =>
      G.loopless.irrefl x ((hC_adj_equiv C C x hx x hx y hy x hx).mp hxy)
  }
  have hH_adj_all : ∀ {C₁ C₂ : ↥P}, H.Adj C₁ C₂ → ∀ x ∈ C₁.1, ∀ y ∈ C₂.1, G.Adj x y := by
    intro C₁ C₂ ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ x hx y hy
    exact (hC_adj_equiv C₁ C₂ x₀ hx₀ x hx y₀ hy₀ y hy).mp hxy₀
  have hH_conn : H.Connected := by
    have hneP : Nonempty ↥P := ⟨⟨tc a, Finset.mem_image_of_mem tc (Finset.mem_univ a)⟩⟩
    refine ⟨fun C₁ C₂ => ?_⟩
    obtain ⟨x₁, hx₁⟩ := hC_ne C₁
    obtain ⟨x₂, hx₂⟩ := hC_ne C₂
    obtain ⟨w⟩ := hconn.preconnected x₁ x₂
    have aux : ∀ {u v : V} (q : G.Walk u v) (Cu Cv : ↥P), u ∈ Cu.1 → v ∈ Cv.1 → H.Reachable Cu Cv := by
      intro u v q
      induction q with
      | nil =>
        intro Cu Cv hu hv
        have heq : Cu = Cv := Subtype.ext (by
          obtain ⟨a1, _, ha1⟩ := Finset.mem_image.mp Cu.2
          obtain ⟨a2, _, ha2⟩ := Finset.mem_image.mp Cv.2
          rw [← ha1] at hu ⊢; rw [← ha2] at hv ⊢
          rw [← htc_eq a1 u (Finset.mem_filter.mp hu).2, htc_eq a2 u (Finset.mem_filter.mp hv).2])
        subst heq; exact SimpleGraph.Reachable.refl Cu
      | @cons u z v huz q' ih =>
        intro Cu Cv hu hv
        let Cz : ↥P := ⟨tc z, Finset.mem_image_of_mem tc (Finset.mem_univ z)⟩
        have hstep : H.Adj Cu Cz := ⟨u, hu, z, htc_mem z, huz⟩
        exact (SimpleGraph.Adj.reachable hstep).trans (ih Cz Cv (htc_mem z) hv)
    exact aux w C₁ C₂ hx₁ hx₂
  have hH_vt : IsVertexTransitive H := by
    intro C₁ C₂
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp C₁.2
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp C₂.2
    obtain ⟨f, hf⟩ := hvt x₁ x₂
    have hmapP : ∀ C : ↥P, C.1.image f ∈ P := fun C => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp C.2
      rw [htc_map f x]; exact Finset.mem_image_of_mem tc (Finset.mem_univ (f x))
    have hmapP_symm : ∀ C : ↥P, C.1.image f.symm ∈ P := fun C => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp C.2
      rw [htc_map f.symm x]; exact Finset.mem_image_of_mem tc (Finset.mem_univ (f.symm x))
    let g : H ≃g H := {
      toFun := fun C => ⟨C.1.image f, hmapP C⟩
      invFun := fun C => ⟨C.1.image f.symm, hmapP_symm C⟩
      left_inv := fun C => Subtype.ext (by ext w; simp)
      right_inv := fun C => Subtype.ext (by ext w; simp)
      map_rel_iff' := by
        intro D₁ D₂
        constructor
        · rintro ⟨u, hu, v, hv, huv⟩
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
          exact ⟨x, hx, y, hy, f.map_rel_iff.mp huv⟩
        · rintro ⟨x, hx, y, hy, hxy⟩
          exact ⟨f x, Finset.mem_image_of_mem f hx, f y, Finset.mem_image_of_mem f hy, f.map_rel_iff.mpr hxy⟩
    }
    refine ⟨g, Subtype.ext ?_⟩
    dsimp [g]; rw [← hx₁, ← hx₂, htc_map f x₁, hf]
  have hH_reg : H.IsRegularOfDegree m := by
    intro C
    obtain ⟨x, hxC⟩ := hC_ne C
    have hclosed : ∀ u ∈ G.neighborFinset x, ∀ y, G.neighborFinset y = G.neighborFinset u → y ∈ G.neighborFinset x := by
      intro u hu y hyu
      rw [G.mem_neighborFinset] at hu ⊢
      have := Finset.ext_iff.mp hyu x; simp only [SimpleGraph.mem_neighborFinset] at this
      exact (this.mpr hu.symm).symm
    have hmul := hdvd_of_closed (G.neighborFinset x) hclosed
    have hxdeg : (G.neighborFinset x).card = 4 * m := by rw [← hm_eq]; exact hreg x
    rw [hxdeg, ht_eq4] at hmul
    have himg_eq : ((G.neighborFinset x).image tc).card = (H.neighborFinset C).card := by
      refine Finset.card_bij (fun D hD => ⟨D, ?_⟩) ?_ ?_ ?_
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hD; exact Finset.mem_image_of_mem tc (Finset.mem_univ u)
      · intro D hD
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hD
        rw [H.mem_neighborFinset]
        exact ⟨x, hxC, u, htc_mem u, (G.mem_neighborFinset _ _).mp hu⟩
      · intro D₁ _ D₂ _ heq; exact congrArg Subtype.val heq
      · intro D hD
        rw [H.mem_neighborFinset] at hD
        obtain ⟨y, hyD⟩ := hC_ne D
        have hxy : G.Adj x y := hH_adj_all hD x hxC y hyD
        have hDeq : tc y = D.1 := by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp D.2
          rw [← hu] at hyD ⊢; exact htc_eq u y (Finset.mem_filter.mp hyD).2
        exact ⟨D.1, Finset.mem_image.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hxy, hDeq⟩, Subtype.ext rfl⟩
    change (H.neighborFinset C).card = m
    omega
  have hcardP : Fintype.card ↥P = 2 * m + 1 := by rw [Fintype.card_coe, hP_card]
  have hm_ge2 : 2 ≤ m := by
    have heven := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ C : ↥P, H.degree C = m * (2 * m + 1) := by
      rw [Finset.sum_congr rfl (fun C _ => hH_reg C), Finset.sum_const, Finset.card_univ, hcardP, smul_eq_mul, mul_comm]
    rw [hsum] at heven
    by_contra hlt2
    have hm1 : m = 1 := by omega
    rw [hm1] at heven; omega
  obtain ⟨cyc, hcyce, hcyclen, hcyc_chain, hcyc_nd, hcyc_close⟩ :=
    ham_cycle_of_two_mul_add_one hH_conn hH_vt hH_reg hm_ge2 hcardP
  -- Weave 4 times around cyc to obtain a Hamiltonian path of G!
  have hC_card4 : ∀ C : ↥P, C.1.card = 4 := fun C => by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp C.2
    exact (htc_card x a).trans ht_eq4
  let elem (C : ↥P) (r : Fin 4) : V := ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card4 C] : Fintype.card ↥C.1 = 4)).symm r).1
  have helem_mem : ∀ C r, elem C r ∈ C.1 := fun C r =>
    ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card4 C] : Fintype.card ↥C.1 = 4)).symm r).2
  have helem_inj : ∀ C, Function.Injective (elem C) := fun C r₁ r₂ h =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hC_card4 C] : Fintype.card ↥C.1 = 4)).symm.injective (Subtype.ext h)
  let layer (r : Fin 4) : List V := cyc.map (fun C => elem C r)
  have hlayer_ne : ∀ r, layer r ≠ [] := fun r => by simp [layer, hcyce]
  have hlayer_chain : ∀ r, (layer r).IsChain G.Adj := fun r => by
    rw [List.isChain_map]
    exact hcyc_chain.imp fun C₁ C₂ h => hH_adj_all h _ (helem_mem C₁ r) _ (helem_mem C₂ r)
  have hlayer_head : ∀ r, (layer r).head (hlayer_ne r) = elem (cyc.head hcyce) r := fun r => by
    simp [layer, List.head_map]
  have hlayer_last : ∀ r, (layer r).getLast (hlayer_ne r) = elem (cyc.getLast hcyce) r := fun r => by
    simp [layer, List.getLast_map]
  have hlink_layer : ∀ r₁ r₂, G.Adj ((layer r₁).getLast (hlayer_ne r₁)) ((layer r₂).head (hlayer_ne r₂)) := fun r₁ r₂ => by
    rw [hlayer_last, hlayer_head]
    exact hH_adj_all hcyc_close _ (helem_mem _ r₁) _ (helem_mem _ r₂)
  let big := layer 0 ++ layer 1 ++ layer 2 ++ layer 3
  have h01_ne : layer 0 ++ layer 1 ≠ [] := List.append_ne_nil_of_left_ne_nil (hlayer_ne 0) _
  have h012_ne : layer 0 ++ layer 1 ++ layer 2 ≠ [] := List.append_ne_nil_of_left_ne_nil h01_ne _
  have hbig_ne : big ≠ [] := List.append_ne_nil_of_left_ne_nil h012_ne _
  have h01_chain : (layer 0 ++ layer 1).IsChain G.Adj :=
    isChain_append (hlayer_ne 0) (hlayer_ne 1) (hlayer_chain 0) (hlayer_chain 1) (hlink_layer 0 1)
  have h012_chain : (layer 0 ++ layer 1 ++ layer 2).IsChain G.Adj :=
    isChain_append h01_ne (hlayer_ne 2) h01_chain (hlayer_chain 2)
      (by rw [List.getLast_append_of_ne_nil h01_ne (hlayer_ne 1)]; exact hlink_layer 1 2)
  have hbig_chain : big.IsChain G.Adj :=
    isChain_append h012_ne (hlayer_ne 3) h012_chain (hlayer_chain 3)
      (by rw [List.getLast_append_of_ne_nil h012_ne (hlayer_ne 2)]; exact hlink_layer 2 3)
  have hdisj_C : ∀ C₁ C₂ : ↥P, C₁ ≠ C₂ → ∀ x ∈ C₁.1, x ∉ C₂.1 := by
    intro C₁ C₂ hne x hx₁ hx₂
    obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp C₁.2
    obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp C₂.2
    rw [← hu₁] at hx₁; rw [← hu₂] at hx₂
    exact hne (Subtype.ext (by rw [← hu₁, ← hu₂, ← htc_eq u₁ x (Finset.mem_filter.mp hx₁).2, htc_eq u₂ x (Finset.mem_filter.mp hx₂).2]))
  have hlayer_nd : ∀ r, (layer r).Nodup := fun r =>
    hcyc_nd.map_on fun C₁ _ C₂ _ heq => by
      by_contra hne
      exact hdisj_C C₁ C₂ hne (elem C₁ r) (helem_mem C₁ r) (heq ▸ helem_mem C₂ r)
  have hlayer_disj : ∀ r₁ r₂, r₁ ≠ r₂ → ∀ x ∈ layer r₁, x ∉ layer r₂ := by
    intro r₁ r₂ hne x hx₁ hx₂
    obtain ⟨C₁, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨C₂, _, heq⟩ := List.mem_map.mp hx₂
    by_cases hCeq : C₁ = C₂
    · subst hCeq; exact hne (helem_inj C₁ heq.symm)
    · exact hdisj_C C₁ C₂ hCeq (elem C₁ r₁) (helem_mem C₁ r₁) (heq ▸ helem_mem C₂ r₂)
  have hbig_nd : big.Nodup := by
    simp only [big, List.nodup_append, List.mem_append]
    refine ⟨⟨⟨hlayer_nd 0, hlayer_nd 1, fun x h0 y h1 heq => hlayer_disj 0 1 (by decide) x h0 (heq ▸ h1)⟩,
      hlayer_nd 2, fun x h01 y h2 heq => by rcases h01 with h0 | h1; exact hlayer_disj 0 2 (by decide) x h0 (heq ▸ h2); exact hlayer_disj 1 2 (by decide) x h1 (heq ▸ h2)⟩,
      hlayer_nd 3, fun x h012 y h3 heq => by
        rcases h012 with (h0 | h1) | h2
        · exact hlayer_disj 0 3 (by decide) x h0 (heq ▸ h3)
        · exact hlayer_disj 1 3 (by decide) x h1 (heq ▸ h3)
        · exact hlayer_disj 2 3 (by decide) x h2 (heq ▸ h3)⟩
  have hbig_len : big.length = Fintype.card V := by
    simp only [big, layer, List.length_append, List.length_map, hcyclen]
    omega
  exact hamiltonian_of_list big hbig_ne hbig_chain hbig_nd hbig_len

/-! ## Independent-set helpers on integer intervals -/

/-- An independent set (no two consecutive integers) in `[a, a + 2*m - 1]` has size ≤ m. -/
private lemma card_no_consec_even_le (a m : ℕ) (S : Finset ℕ)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x < a + 2 * m)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) : S.card ≤ m := by
  let f (x : ℕ) : ℕ := (x - a) / 2
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxa := (hsub x hx).1; have hya := (hsub y hy).1
    dsimp [f] at hxy
    by_contra hne
    by_cases hlt : x < y
    · have : y = x + 1 := by omega
      subst this; exact hnc x hx hy
    · have : x = y + 1 := by omega
      subst this; exact hnc y hy hx
  have himg : S.image f ⊆ Finset.range m := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have ⟨h1, h2⟩ := hsub x hx
    exact Finset.mem_range.mpr (by dsimp [f]; omega)
  calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card himg
    _ = m := Finset.card_range m

/-- An independent set (no two consecutive integers) in `[a, a + 2*m]` has size ≤ m + 1. -/
private lemma card_no_consec_odd_le (a m : ℕ) (S : Finset ℕ)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x ≤ a + 2 * m)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) : S.card ≤ m + 1 := by
  exact card_no_consec_even_le a (m + 1) S (fun x hx => by have := hsub x hx; omega) hnc

/-- If an independent set S in `[a, a + 2*m]` achieves size `m + 1`, then `S = {a, a+2, ..., a+2*m}`. -/
private lemma no_consec_odd_eq (a m : ℕ) (S : Finset ℕ)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x ≤ a + 2 * m)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) (hcard : S.card = m + 1) :
    ∀ t ≤ m, a + 2 * t ∈ S := by
  induction m generalizing a S with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have := hsub x hx
    have : x = a := by omega
    subst this; simpa using hx
  | succ k ih =>
    have ha_in : a ∈ S := by
      by_contra ha_not
      have hle := card_no_consec_even_le (a + 1) (k + 1) S
        (fun x hx => by have := hsub x hx; have : x ≠ a := fun e => ha_not (e ▸ hx); omega) hnc
      omega
    have ha1_not : a + 1 ∉ S := hnc a ha_in
    let S' := S.erase a
    have hS'_card : S'.card = k + 1 := by rw [Finset.card_erase_of_mem ha_in, hcard]; omega
    have hS'_sub : ∀ x ∈ S', a + 2 ≤ x ∧ x ≤ (a + 2) + 2 * k := by
      intro x hx
      have ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
      have ⟨h1, h2⟩ := hsub x hxS
      have hne1 : x ≠ a + 1 := fun e => ha1_not (e ▸ hxS)
      omega
    have hS'_nc : ∀ x ∈ S', x + 1 ∉ S' := fun x hx h1 =>
      hnc x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp h1).2
    have hih := ih (a + 2) S' hS'_sub hS'_nc hS'_card
    intro t ht
    cases t with
    | zero => simpa using ha_in
    | succ r =>
      have hm := hih r (by omega)
      have heq : a + 2 + 2 * r = a + 2 * (r + 1) := by omega
      rw [← heq]
      exact (Finset.mem_erase.mp hm).2

/-- If an independent set S in `[a, a + 2*m - 1]` has size `m`, it hits every pair `{a + 2*t, a + 2*t + 1}`. -/
private lemma no_consec_even_hits_pair (a m : ℕ) (S : Finset ℕ)
    (hsub : ∀ x ∈ S, a ≤ x ∧ x < a + 2 * m)
    (hnc : ∀ x ∈ S, x + 1 ∉ S) (hcard : S.card = m) (t : ℕ) (ht : t < m) :
    a + 2 * t ∈ S ∨ a + 2 * t + 1 ∈ S := by
  by_contra hboth
  push Not at hboth
  let f (x : ℕ) : ℕ := (x - a) / 2
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    have hxa := (hsub x hx).1; have hya := (hsub y hy).1
    dsimp [f] at hxy
    by_contra hne
    by_cases hlt : x < y
    · have : y = x + 1 := by omega; subst this; exact hnc x hx hy
    · have : x = y + 1 := by omega; subst this; exact hnc y hy hx
  have himg : S.image f ⊆ (Finset.range m).erase t := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have ⟨h1, h2⟩ := hsub x hx
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    intro heq
    dsimp [f] at heq
    have : x = a + 2 * t ∨ x = a + 2 * t + 1 := by omega
    rcases this with rfl | rfl
    · exact hboth.1 hx
    · exact hboth.2 hx
  have hle := Finset.card_le_card himg
  rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_erase_of_mem (Finset.mem_range.mpr ht), Finset.card_range] at hle
  omega

/-! ## Main Theorem for n = 2d + 4 (d ≥ 3) -/

set_option maxHeartbeats 8000000 in
private lemma ham_of_two_mul_deg_add_four [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : IsVertexTransitive G) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd3 : 3 ≤ d) (hcard : Fintype.card V = 2 * d + 4) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨l, hne, hc, hnd, hmax⟩ := exists_longest_path (G := G) hconn.nonempty
  set n := Fintype.card V
  by_cases hfull : l.length = n
  · exact hamiltonian_of_list l hne hc hnd hfull
  have hlt : l.length < n := lt_of_le_of_ne hnd.length_le_card hfull
  have hlen_ge2 : 2 ≤ l.length := by
    have h0 : 0 < (G.neighborFinset (l.head hne)).card := by
      change 0 < G.degree (l.head hne); rw [hreg]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h0
    have hwa := ((G.mem_neighborFinset _ _).mp hw).symm
    have hw_in := adj_head_mem_of_longest hne hc hnd hmax hwa
    by_contra hlt2
    have h1 : l.length = 1 := by have := List.length_pos_of_ne_nil hne; omega
    cases l with
    | nil => exact hne rfl
    | cons x rest =>
      have : rest = [] := by simpa using h1
      subst this; simp at hw_in; exact hwa.ne hw_in
  have hhead : l.head hne = l[0]'(by omega) := List.head_eq_getElem_zero hne
  have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem hne
  set k := l.length - 1 with hk_def
  have hno_close : ¬ G.Adj (l[k]'(by omega)) (l[0]'(by omega)) := by
    intro hcl
    have := cycle_length_eq_card hconn hne hc hnd (by rwa [hlast, hhead]) hmax
    omega
  let A : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i + 1 < l.length then G.Adj (l[0]'(by omega)) (l[i + 1]'hi) else False
  let B : Finset ℕ := (Finset.range k).filter fun i =>
    if hi : i < l.length then G.Adj (l[k]'(by omega)) (l[i]'hi) else False
  have hdisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hiA hiB => ?_
    have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
    have h1 : G.Adj (l[0]'(by omega)) (l[i + 1]'(by omega)) := by
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hiA).2
    have h2 : G.Adj (l[k]'(by omega)) (l[i]'(by omega)) := by
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hiB).2
    obtain ⟨c, hce, hclen, hcc, hcnd, hclose⟩ := posa_cycle hne hc hnd i (by omega) h1 h2
    have := cycle_length_eq_card hconn hce hcc hcnd hclose (fun l' hc' hnd' => hclen.symm ▸ hmax l' hc' hnd')
    omega
  have hA_card : A.card = d := by
    have hd0 : (G.neighborFinset (l[0]'(by omega))).card = d := hreg _
    rw [← hd0]
    refine Finset.card_bij (fun i hi => l[i + 1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i + 1 < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ + 1 < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i₁ + 1, h1⟩) (a₂ := ⟨i₂ + 1, h2⟩) heq)
      dsimp at this; omega
    · intro w hw
      have hwa : G.Adj w (l.head hne) := by rw [hhead]; exact ((G.mem_neighborFinset _ _).mp hw).symm
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (adj_head_mem_of_longest hne hc hnd hmax hwa)
      have hj_ne0 : j ≠ 0 := fun h0 => by subst h0; exact hwa.ne (by simp [hhead])
      refine ⟨j - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by congr 1; omega⟩
      simp only [show j - 1 + 1 < l.length by omega, dite_true]
      have : j - 1 + 1 = j := by omega
      simpa [this, hhead] using hwa.symm
  have hB_card : B.card = d := by
    have hdk : (G.neighborFinset (l[k]'(by omega))).card = d := hreg _
    rw [← hdk]
    refine Finset.card_bij (fun i hi => l[i]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1; omega)) ?_ ?_ ?_
    · intro i hi
      have hi_lt : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [G.mem_neighborFinset]
      simpa [show i < l.length by omega] using (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1; omega
      have h2 : i₂ < l.length := by have := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨i₁, h1⟩) (a₂ := ⟨i₂, h2⟩) heq)
      dsimp at this; exact this
    · intro w hw
      have hwa : G.Adj w (l.getLast hne) := by rw [hlast]; exact ((G.mem_neighborFinset _ _).mp hw).symm
      obtain ⟨j, hj_lt, rfl⟩ := List.getElem_of_mem (adj_last_mem_of_longest hne hc hnd hmax hwa)
      have hj_nek : j ≠ k := fun h0 => by subst h0; exact ((G.mem_neighborFinset _ _).mp hw).ne rfl
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
      simp only [show j < l.length by omega, dite_true]
      exact (G.mem_neighborFinset _ _).mp hw
  have hsub_union : A ∪ B ⊆ Finset.range k := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h2d_le_k : 2 * d ≤ k := by
    calc 2 * d = A.card + B.card := by rw [hA_card, hB_card]; ring
      _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card hsub_union
      _ = k := Finset.card_range k
  -- Common helpers for outside vertices w ∈ R = univ \ l.toFinset
  let R : Finset V := Finset.univ \ l.toFinset
  have hR_card : R.card = n - l.length := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, List.toFinset_card_of_nodup hnd]
  have hmemR : ∀ w : V, w ∈ R ↔ w ∉ l := fun w => by simp [R]
  have hnot_ends : ∀ w ∈ R, ¬G.Adj w (l[0]'(by omega)) ∧ ¬G.Adj w (l[k]'(by omega)) := by
    intro w hw
    have hwn := (hmemR w).mp hw
    exact ⟨fun h => hwn (adj_head_mem_of_longest hne hc hnd hmax (by rwa [hhead])),
           fun h => hwn (adj_last_mem_of_longest hne hc hnd hmax (by rwa [hlast]))⟩
  let idxN (w : V) : Finset ℕ := (Finset.range l.length).filter fun j =>
    if hj : j < l.length then G.Adj w (l[j]'hj) else False
  have hidxN_sub : ∀ w ∈ R, ∀ j ∈ idxN w, 1 ≤ j ∧ j < k := by
    intro w hw j hj
    have hjlt : j < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hadj : G.Adj w (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
    have h0 : j ≠ 0 := fun e => by subst e; exact (hnot_ends w hw).1 hadj
    have hk' : j ≠ k := fun e => by subst e; exact (hnot_ends w hw).2 hadj
    omega
  have hidxN_card : ∀ w ∈ R, (idxN w).card = (G.neighborFinset w ∩ l.toFinset).card := by
    intro w _
    refine Finset.card_bij (fun j hj => l[j]'(Finset.mem_range.mp (Finset.mem_filter.mp hj).1)) ?_ ?_ ?_
    · intro j hj
      have hjlt : j < l.length := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (by simpa [hjlt] using (Finset.mem_filter.mp hj).2),
        List.mem_toFinset.mpr (List.getElem_mem hjlt)⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨j₁, h1⟩) (a₂ := ⟨j₂, h2⟩) heq)
      dsimp at this; exact this
    · intro x hx
      have ⟨hxn, hxl⟩ := Finset.mem_inter.mp hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxl)
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simpa [hj] using (G.mem_neighborFinset _ _).mp hxn⟩, rfl⟩
  have hidxN_deg : ∀ w ∈ R, (idxN w).card + (G.neighborFinset w ∩ R).card = d := by
    intro w hw
    rw [hidxN_card w hw]
    have hdisj' : Disjoint (G.neighborFinset w ∩ l.toFinset) (G.neighborFinset w ∩ R) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hunion' : (G.neighborFinset w ∩ l.toFinset) ∪ (G.neighborFinset w ∩ R) = G.neighborFinset w := by
      ext x; simp [R]; tauto
    rw [← Finset.card_union_of_disjoint hdisj', hunion']
    exact hreg w
  have hidxN_no_consec : ∀ w ∈ R, ∀ j ∈ idxN w, j + 1 ∉ idxN w := by
    intro w hw j hj hj1
    have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj1lt := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
    have h1 : G.Adj w (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
    have h2 : G.Adj w (l[j + 1]'hj1lt) := by simpa [hj1lt] using (Finset.mem_filter.mp hj1).2
    obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_insert_adj hc hnd ((hmemR w).mp hw) j hj1lt h1 h2
    have := hmax l' hl'c hl'nd; omega
  have hidxN_notA : ∀ w ∈ R, ∀ j ∈ idxN w, j ∉ A := by
    intro w hw j hj hjA
    have ⟨_, hjk⟩ := hidxN_sub w hw j hj
    have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hwj : G.Adj w (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
    have h0j1 : G.Adj (l[0]'(by omega)) (l[j + 1]'(by omega)) := by
      simpa [show j + 1 < l.length by omega] using (Finset.mem_filter.mp hjA).2
    obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_outside_left hc hnd ((hmemR w).mp hw) j (by omega) hwj h0j1
    have := hmax l' hl'c hl'nd; omega
  have hidxN_notB : ∀ w ∈ R, ∀ j ∈ idxN w, j - 1 ∉ B := by
    intro w hw j hj hjm1B
    have ⟨hj1, hjk⟩ := hidxN_sub w hw j hj
    have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hwj : G.Adj w (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
    have hkj1 : G.Adj (l[k]'(by omega)) (l[j - 1]'(by omega)) := by
      simpa [show j - 1 < l.length by omega] using (Finset.mem_filter.mp hjm1B).2
    have hrev_len : l.reverse.length = l.length := List.length_reverse
    let j' := k - j
    have hj'_lt : j' + 1 < l.reverse.length := by rw [hrev_len]; omega
    have hrev_j : l.reverse[j']'(by omega) = l[j]'hjlt := by rw [List.getElem_reverse]; congr 1; omega
    have hrev_j1 : l.reverse[j' + 1]'hj'_lt = l[j - 1]'(by omega) := by rw [List.getElem_reverse]; congr 1; omega
    have hrev_0 : l.reverse[0]'(by omega) = l[k]'(by omega) := by rw [List.getElem_reverse]; simp [hk_def]
    obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_outside_left
      (isChain_reverse hc) (List.nodup_reverse.mpr hnd)
      (fun h => (hmemR w).mp hw (List.mem_reverse.mp h)) j' hj'_lt
      (by rw [hrev_j]; exact hwj) (by rw [hrev_0, hrev_j1]; exact hkj1)
    have := hmax l' hl'c hl'nd; rw [hrev_len] at hl'len; omega
  -- Helper: if w ∈ R has a neighbor w' ∈ R (a 2-vertex path in R), bounds on idxN w
  have hpath_R_bounds : ∀ {p : List V} (hpne : p ≠ []), p.IsChain G.Adj → p.Nodup →
      (∀ x ∈ p, x ∈ R) → ∀ j ∈ idxN (p.getLast hpne), p.length ≤ j ∧ j + p.length ≤ k := by
    intro p hpne hpc hpnd hpR j hj
    have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hlastR : p.getLast hpne ∈ R := hpR _ (List.getLast_mem hpne)
    have hadj : G.Adj (p.getLast hpne) (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
    constructor
    · by_contra hltp
      obtain ⟨l', hl'gt, hl'c, hl'nd⟩ := splice_prefix_replace hc hnd hpne hpc hpnd
        (fun x hx => (hmemR x).mp (hpR x hx)) j hjlt (by omega) hadj
      have := hmax l' hl'c hl'nd; omega
    · by_contra hgtp
      have hrev_len : l.reverse.length = l.length := List.length_reverse
      let j' := k - j
      have hj'_lt : j' < l.reverse.length := by rw [hrev_len]; omega
      have hrev_j : l.reverse[j']'hj'_lt = l[j]'hjlt := by rw [List.getElem_reverse]; congr 1; omega
      obtain ⟨l', hl'gt, hl'c, hl'nd⟩ := splice_prefix_replace
        (isChain_reverse hc) (List.nodup_reverse.mpr hnd) hpne hpc hpnd
        (fun x hx h => (hmemR x).mp (hpR x hx) (List.mem_reverse.mp h)) j' hj'_lt (by omega)
        (by rw [hrev_j]; exact hadj)
      have := hmax l' hl'c hl'nd; rw [hrev_len] at hl'gt; omega
  -- Now split on k ∈ {2d, 2d + 1, 2d + 2}, i.e. |R| ∈ {3, 2, 1}!
  have hk_cases : k = 2 * d ∨ k = 2 * d + 1 ∨ k = 2 * d + 2 := by omega
  rcases hk_cases with hk2d | hk2d1 | hk2d2
  · -- ============ CASE 1: |R| = 3, k = 2d, A ∪ B = range (2d) ============
    have hR3 : R.card = 3 := by omega
    have hunion : A ∪ B = Finset.range k := by
      apply Finset.eq_of_subset_of_card_le hsub_union
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Finset.card_range]; omega
    -- Subcase 1a: some w ∈ R has NO neighbor in R -> N(w) = N(l[0]) = N(l[k]) -> 3 twins -> ham_of_three_twins!
    by_cases hiso : ∃ w ∈ R, (G.neighborFinset w ∩ R).card = 0
    · obtain ⟨w, hwR, hw0⟩ := hiso
      have hNw_sub_l : ∀ z ∈ G.neighborFinset w, z ∈ l := by
        intro z hz
        by_contra hzl
        have hzR : z ∈ G.neighborFinset w ∩ R := Finset.mem_inter.mpr ⟨hz, (hmemR z).mpr hzl⟩
        have : 0 < (G.neighborFinset w ∩ R).card := Finset.card_pos.mpr ⟨z, hzR⟩
        omega
      have hNw_sub_0 : G.neighborFinset w ⊆ G.neighborFinset (l[0]'(by omega)) := by
        intro z hz
        obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l z hz)
        have hj_in : j ∈ idxN w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
        have ⟨hj1, hjk⟩ := hidxN_sub w hwR j hj_in
        have hjm1_notB := hidxN_notB w hwR j hj_in
        have hjm1_A : j - 1 ∈ A := (Finset.mem_union.mp (hunion ▸ Finset.mem_range.mpr (by omega))).resolve_right hjm1_notB
        rw [G.mem_neighborFinset]
        have h0j : G.Adj (l[0]'(by omega)) (l[j - 1 + 1]'(by omega)) := by
          simpa [show j - 1 + 1 < l.length by omega] using (Finset.mem_filter.mp hjm1_A).2
        have hidx : l[j - 1 + 1]'(by omega) = l[j]'hjlt := by congr 1; omega
        rwa [hidx] at h0j
      have hNw_sub_k : G.neighborFinset w ⊆ G.neighborFinset (l[k]'(by omega)) := by
        intro z hz
        obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l z hz)
        have hj_in : j ∈ idxN w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
        have ⟨hj1, hjk⟩ := hidxN_sub w hwR j hj_in
        have hj_notA := hidxN_notA w hwR j hj_in
        have hj_B : j ∈ B := (Finset.mem_union.mp (hunion ▸ Finset.mem_range.mpr (by omega))).resolve_left hj_notA
        rw [G.mem_neighborFinset]
        simpa [show j < l.length by omega] using (Finset.mem_filter.mp hj_B).2
      have hN0 : G.neighborFinset (l[0]'(by omega)) = G.neighborFinset w :=
        (Finset.eq_of_subset_of_card_le hNw_sub_0 (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])).symm
      have hNk : G.neighborFinset (l[k]'(by omega)) = G.neighborFinset w :=
        (Finset.eq_of_subset_of_card_le hNw_sub_k (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])).symm
      have hw0' : w ≠ l[0]'(by omega) := fun e => (hmemR w).mp hwR (e ▸ List.getElem_mem (by omega))
      have hwk' : w ≠ l[k]'(by omega) := fun e => (hmemR w).mp hwR (e ▸ List.getElem_mem (by omega))
      have h0k' : l[0]'(by omega) ≠ l[k]'(by omega) := fun e => by
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k, by omega⟩) e)
        dsimp at this; omega
      exact ham_of_three_twins hconn hvt hreg hd3 hcard hw0' hwk' h0k' hN0 hNk
    -- Subcase 1b: every w ∈ R has ≥ 1 neighbor in R; since |R| = 3, R has a 3-vertex path w1 - w2 - w3!
    exfalso
    push Not at hiso
    have hR3_ex : ∃ w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ R = {w₁, w₂, w₃} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      have he : (R.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hR3]
      obtain ⟨b, c, hbc, hEq⟩ := Finset.card_eq_two.mp he
      have hb : b ∈ R.erase a := by rw [hEq]; simp
      have hc' : c ∈ R.erase a := by rw [hEq]; simp
      exact ⟨a, b, c, (Finset.mem_erase.mp hb).1.symm, (Finset.mem_erase.mp hc').1.symm, hbc, by rw [← Finset.insert_erase ha, hEq]⟩
    obtain ⟨a, b, c, hab, hac, hbc, hReq⟩ := hR3_ex
    have haR : a ∈ R := by rw [hReq]; simp
    have hbR : b ∈ R := by rw [hReq]; simp
    have hcR : c ∈ R := by rw [hReq]; simp
    -- Every vertex in {a, b, c} has a neighbor in {a, b, c}, so G[R] has a 3-vertex path (w1 - w2 - w3)!
    have hpath3 : ∃ w₁ w₂ w₃ : V, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₂ ≠ w₃ ∧ R = {w₁, w₂, w₃} ∧ G.Adj w₁ w₂ ∧ G.Adj w₂ w₃ := by
      have ha_nb : G.Adj a b ∨ G.Adj a c := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hiso a haR))
        have ⟨hzN, hzR⟩ := Finset.mem_inter.mp hz
        rw [hReq] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl
        · exact absurd ((G.mem_neighborFinset _ _).mp hzN) (G.loopless.irrefl a)
        · exact Or.inl ((G.mem_neighborFinset _ _).mp hzN)
        · exact Or.inr ((G.mem_neighborFinset _ _).mp hzN)
      have hb_nb : G.Adj b a ∨ G.Adj b c := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hiso b hbR))
        have ⟨hzN, hzR⟩ := Finset.mem_inter.mp hz
        rw [hReq] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl
        · exact Or.inl ((G.mem_neighborFinset _ _).mp hzN)
        · exact absurd ((G.mem_neighborFinset _ _).mp hzN) (G.loopless.irrefl b)
        · exact Or.inr ((G.mem_neighborFinset _ _).mp hzN)
      have hc_nb : G.Adj c a ∨ G.Adj c b := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hiso c hcR))
        have ⟨hzN, hzR⟩ := Finset.mem_inter.mp hz
        rw [hReq] at hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl
        · exact Or.inl ((G.mem_neighborFinset _ _).mp hzN)
        · exact Or.inr ((G.mem_neighborFinset _ _).mp hzN)
        · exact absurd ((G.mem_neighborFinset _ _).mp hzN) (G.loopless.irrefl c)
      rcases ha_nb with hab' | hac'
      · rcases hc_nb with hca' | hcb'
        · exact ⟨b, a, c, hab.symm, hbc, hac, by rw [hReq]; ext x; simp; tauto, hab'.symm, hca'.symm⟩
        · exact ⟨a, b, c, hab, hac, hbc, hReq, hab', hcb'.symm⟩
      · rcases hb_nb with hba' | hbc'
        · exact ⟨b, a, c, hab.symm, hbc, hac, by rw [hReq]; ext x; simp; tauto, hba', hac'⟩
        · exact ⟨a, c, b, hac, hab, hbc.symm, by rw [hReq]; ext x; simp; tauto, hac', hbc'.symm⟩
    obtain ⟨w₁, w₂, w₃, h12, h13, h23, hR_123, hadj12, hadj23⟩ := hpath3
    have hw1R : w₁ ∈ R := by rw [hR_123]; simp
    have hw2R : w₂ ∈ R := by rw [hR_123]; simp
    have hw3R : w₃ ∈ R := by rw [hR_123]; simp
    let p31 : List V := [w₃, w₂, w₁]
    have hp31_c : p31.IsChain G.Adj := by simp [p31, hadj23.symm, hadj12.symm]
    have hp31_nd : p31.Nodup := by simp [p31, h23.symm, h13.symm, h12.symm]
    have hp31_R : ∀ x ∈ p31, x ∈ R := fun x hx => by simp only [p31, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> assumption
    have hw1_sub : ∀ j ∈ idxN w₁, 3 ≤ j ∧ j ≤ 3 + 2 * (d - 3) := by
      intro j hj
      have hb := hpath_R_bounds (p := p31) (by simp [p31]) hp31_c hp31_nd hp31_R j (by simpa [p31] using hj)
      simp [p31] at hb; omega
    have hw1_le : (idxN w₁).card ≤ d - 2 := by
      have := card_no_consec_odd_le 3 (d - 3) (idxN w₁) hw1_sub (hidxN_no_consec w₁ hw1R)
      omega
    have hw1_Rle : (G.neighborFinset w₁ ∩ R).card ≤ 2 := by
      have hsub : G.neighborFinset w₁ ∩ R ⊆ {w₂, w₃} := by
        intro x hx; have ⟨hxN, hxR⟩ := Finset.mem_inter.mp hx
        rw [hR_123] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl
        · exact absurd ((G.mem_neighborFinset _ _).mp hxN) (G.loopless.irrefl w₁)
        · exact Or.inl rfl
        · exact Or.inr rfl
      calc (G.neighborFinset w₁ ∩ R).card ≤ ({w₂, w₃} : Finset V).card := Finset.card_le_card hsub
        _ = 2 := Finset.card_pair h23
    have hw1_deg := hidxN_deg w₁ hw1R
    have hw1_R2 : (G.neighborFinset w₁ ∩ R).card = 2 := by omega
    have hw1_idx_eq : (idxN w₁).card = d - 2 := by omega
    -- Therefore w1 ~ w3 too (R is a triangle K_3)!
    have hadj13 : G.Adj w₁ w₃ := by
      have hsub : G.neighborFinset w₁ ∩ R ⊆ {w₂, w₃} := by
        intro x hx; have ⟨hxN, hxR⟩ := Finset.mem_inter.mp hx
        rw [hR_123] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
        rcases hxR with rfl | rfl | rfl
        · exact absurd ((G.mem_neighborFinset _ _).mp hxN) (G.loopless.irrefl w₁)
        · exact Or.inl rfl
        · exact Or.inr rfl
      have heq : G.neighborFinset w₁ ∩ R = {w₂, w₃} :=
        Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h23, hw1_R2])
      have h3m : w₃ ∈ G.neighborFinset w₁ ∩ R := by rw [heq]; simp
      exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h3m).1
    -- Same exact argument for w₂ and w₃: idxN w₁ = idxN w₂ = idxN w₃ = {3, 5, ..., 2d-3}!
    have hK3_eq : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → R = {u, v, w} →
        G.Adj u v → G.Adj v w → G.Adj u w →
        ∀ t ≤ d - 3, 3 + 2 * t ∈ idxN u := by
      intro u v w huv huw hvw hRu h1 h2 h3
      let pu : List V := [w, v, u]
      have hpu_c : pu.IsChain G.Adj := by simp [pu, h2.symm, h1.symm]
      have hpu_nd : pu.Nodup := by simp [pu, hvw.symm, huw.symm, huv.symm]
      have hpu_R : ∀ x ∈ pu, x ∈ R := fun x hx => by
        rw [hRu]; simp only [pu, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl <;> simp
      have huR : u ∈ R := by rw [hRu]; simp
      have hu_sub : ∀ j ∈ idxN u, 3 ≤ j ∧ j ≤ 3 + 2 * (d - 3) := fun j hj => by
        have hb := hpath_R_bounds (p := pu) (by simp [pu]) hpu_c hpu_nd hpu_R j (by simpa [pu] using hj)
        simp [pu] at hb; omega
      have hu_R2 : (G.neighborFinset u ∩ R).card = 2 := by
        have hsub : G.neighborFinset u ∩ R = {v, w} := by
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hRu, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl | rfl⟩; exact absurd hx (G.loopless.irrefl _); exact Or.inl rfl; exact Or.inr rfl
          · rintro (rfl | rfl); exact ⟨h1, Or.inr (Or.inl rfl)⟩; exact ⟨h3, Or.inr (Or.inr rfl)⟩
        rw [hsub, Finset.card_pair hvw]
      have hu_deg := hidxN_deg u huR
      exact no_consec_odd_eq 3 (d - 3) (idxN u) hu_sub (hidxN_no_consec u huR) (by omega)
    by_cases hd3_eq : d = 3
    · -- d = 3: every neighbor of R on l is l[3], so l[3] is a cut-vertex! Contradicts two_connected!
      have hR_only3 : ∀ x ∈ R, ∀ y ∉ R, y ≠ l[3]'(by omega) → ¬G.Adj x y := by
        intro x hxR y hyR hy3 hxy
        have hyl : y ∈ l := by by_contra h; exact hyR ((hmemR y).mpr h)
        obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem hyl
        have hj_in : j ∈ idxN x := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using hxy⟩
        have hj3 : j = 3 := by
          rw [hR_123] at hxR; simp only [Finset.mem_insert, Finset.mem_singleton] at hxR
          rcases hxR with hxw1 | hxw2 | hxw3
          · rw [hxw1] at hj_in
            have hb := hpath_R_bounds (p := [w₃, w₂, w₁]) (by simp) hp31_c hp31_nd hp31_R j (by simpa using hj_in)
            simp at hb; omega
          · rw [hxw2] at hj_in
            have hb := hpath_R_bounds (p := [w₁, w₃, w₂]) (by simp) (by simp [hadj13, hadj23.symm])
              (by simp [h13, h12, h23.symm]) (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption) j (by simpa using hj_in)
            simp at hb; omega
          · rw [hxw3] at hj_in
            have hb := hpath_R_bounds (p := [w₁, w₂, w₃]) (by simp) (by simp [hadj12, hadj23])
              (by simp [h12, h13, h23]) (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> assumption) j (by simpa using hj_in)
            simp at hb; omega
        subst hj3; exact hy3 rfl
      have hne_univ : R ∪ {l[3]'(by omega)} ≠ Finset.univ := by
        intro h
        have hle : (R ∪ {l[3]'(by omega)}).card ≤ 4 := by
          calc (R ∪ {l[3]'(by omega)}).card ≤ R.card + 1 := Finset.card_union_le _ _
            _ = 4 := by omega
        rw [h, Finset.card_univ] at hle; omega
      obtain ⟨x, hxR, y, hyR, hy3, hxy⟩ := two_connected hconn hvt (by omega) (l[3]'(by omega)) R
        ⟨w₁, hw1R⟩ (by simp [R]) hne_univ
      exact hR_only3 x hxR y hyR hy3 hxy
    · -- d ≥ 4: 3 ∈ idxN w₁ and 5 ∈ idxN w₃ -> splice [w₁, w₂, w₃] between l[3] and l[5]!
      have h3_w1 : 3 ∈ idxN w₁ := hK3_eq w₁ w₂ w₃ h12 h13 h23 hR_123 hadj12 hadj23 hadj13 0 (by omega)
      have h5_w3 : 5 ∈ idxN w₃ := hK3_eq w₃ w₂ w₁ h23.symm h13.symm h12.symm
        (by rw [hR_123]; ext x; simp; tauto) hadj23.symm hadj12.symm hadj13.symm 1 (by omega)
      have hw1_3 : G.Adj (l[3]'(by omega)) w₁ := ((by simpa [show 3 < l.length by omega] using (Finset.mem_filter.mp h3_w1).2 : G.Adj w₁ (l[3]'(by omega)))).symm
      have hw3_5 : G.Adj w₃ (l[5]'(by omega)) := by simpa [show 5 < l.length by omega] using (Finset.mem_filter.mp h5_w3).2
      let p123 : List V := [w₁, w₂, w₃]
      obtain ⟨l', hl'gt, hl'c, hl'nd⟩ := splice_path_replace hc hnd (p := p123) (by simp [p123])
        (by simp [p123, hadj12, hadj23]) (by simp [p123, h12, h13, h23])
        (fun x hx => by simp only [p123, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl <;> exact (hmemR _).mp ‹_›)
        3 5 (by decide) (by omega) (by simp [p123]) (by simpa [p123] using hw1_3) (by simpa [p123] using hw3_5)
      have := hmax l' hl'c hl'nd; omega
  · -- ============ CASE 2: |R| = 2, k = 2d + 1, |gap| = 1 ============
    have hR2 : R.card = 2 := by omega
    obtain ⟨w₁, w₂, hw12, hReq⟩ := Finset.card_eq_two.mp hR2
    have hw1R : w₁ ∈ R := by rw [hReq]; simp
    have hw2R : w₂ ∈ R := by rw [hReq]; simp
    by_cases hadj12 : G.Adj w₁ w₂
    · -- Subcase 2b: w₁ ~ w₂ -> S1, S2 ⊆ {2, ..., 2d-1}, |S1| = |S2| = d - 1, forces 2, 5 ∈ S1 ∩ S2!
      exfalso
      have hwR1 (u v : V) (huv : u ≠ v) (hRu : R = {u, v}) (huv_adj : G.Adj u v) : (G.neighborFinset u ∩ R).card = 1 := by
        have heq : G.neighborFinset u ∩ R = {v} := by
          ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, hRu, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hx, rfl | rfl⟩; exact absurd hx (G.loopless.irrefl _); rfl
          · rintro rfl; exact ⟨huv_adj, Or.inr rfl⟩
        rw [heq, Finset.card_singleton]
      have hS1_card : (idxN w₁).card = d - 1 := by
        have := hidxN_deg w₁ hw1R; rw [hwR1 w₁ w₂ hw12 hReq hadj12] at this; omega
      have hS2_card : (idxN w₂).card = d - 1 := by
        have := hidxN_deg w₂ hw2R; rw [hwR1 w₂ w₁ hw12.symm (by rw [hReq, Finset.pair_comm]) hadj12.symm] at this; omega
      have hS1_sub : ∀ j ∈ idxN w₁, 2 ≤ j ∧ j < 2 + 2 * (d - 1) := fun j hj => by
        have hb := hpath_R_bounds (p := [w₂, w₁]) (by simp) (by simp [hadj12.symm]) (by simp [hw12.symm])
          (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) j (by simpa using hj)
        simp at hb; omega
      have hS2_sub : ∀ j ∈ idxN w₂, 2 ≤ j ∧ j < 2 + 2 * (d - 1) := fun j hj => by
        have hb := hpath_R_bounds (p := [w₁, w₂]) (by simp) (by simp [hadj12]) (by simp [hw12])
          (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption) j (by simpa using hj)
        simp at hb; omega
      -- No j ∈ idxN w₁ and m ∈ idxN w₂ with 1 ≤ |j - m| ≤ 2!
      have hgap3 : ∀ j ∈ idxN w₁, ∀ m ∈ idxN w₂, j ≠ m → 3 ≤ j - m ∨ 3 ≤ m - j := by
        intro j hj m hm hne
        by_contra hclose'
        have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hmlt := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
        have hw1j : G.Adj w₁ (l[j]'hjlt) := by simpa [hjlt] using (Finset.mem_filter.mp hj).2
        have hw2m : G.Adj w₂ (l[m]'hmlt) := by simpa [hmlt] using (Finset.mem_filter.mp hm).2
        by_cases hlt' : j < m
        · obtain ⟨l', hl'gt, hl'c, hl'nd⟩ := splice_path_replace hc hnd (p := [w₁, w₂]) (by simp)
            (by simp [hadj12]) (by simp [hw12])
            (fun x hx => by simp at hx; rcases hx with h | h; (rw [h]; exact (hmemR _).mp hw1R); rw [h]; exact (hmemR _).mp hw2R)
            j m hlt' hmlt (by simp; omega) (by simpa using hw1j.symm) (by simpa using hw2m)
          have := hmax l' hl'c hl'nd; omega
        · obtain ⟨l', hl'gt, hl'c, hl'nd⟩ := splice_path_replace hc hnd (p := [w₂, w₁]) (by simp)
            (by simp [hadj12.symm]) (by simp [hw12.symm])
            (fun x hx => by simp at hx; rcases hx with h | h; (rw [h]; exact (hmemR _).mp hw2R); rw [h]; exact (hmemR _).mp hw1R)
            m j (by omega) hjlt (by simp; omega) (by simpa using hw2m.symm) (by simpa using hw1j)
          have := hmax l' hl'c hl'nd; omega
      have hp1_0 := no_consec_even_hits_pair 2 (d - 1) (idxN w₁) hS1_sub (hidxN_no_consec w₁ hw1R) hS1_card 0 (by omega)
      have hp1_1 := no_consec_even_hits_pair 2 (d - 1) (idxN w₁) hS1_sub (hidxN_no_consec w₁ hw1R) hS1_card 1 (by omega)
      have hp2_0 := no_consec_even_hits_pair 2 (d - 1) (idxN w₂) hS2_sub (hidxN_no_consec w₂ hw2R) hS2_card 0 (by omega)
      have hp2_1 := no_consec_even_hits_pair 2 (d - 1) (idxN w₂) hS2_sub (hidxN_no_consec w₂ hw2R) hS2_card 1 (by omega)
      simp only [mul_zero, add_zero, mul_one] at hp1_0 hp1_1 hp2_0 hp2_1
      have h2_in1 : 2 ∈ idxN w₁ := by
        rcases hp1_0 with h | h
        · exact h
        · rcases hp2_1 with h4 | h5
          · have := hgap3 3 h 4 h4 (by omega); omega
          · have := hgap3 3 h 5 h5 (by omega); omega
      have h2_in2 : 2 ∈ idxN w₂ := by
        rcases hp2_0 with h | h
        · exact h
        · rcases hp1_1 with h4 | h5
          · have := hgap3 4 h4 3 h (by omega); omega
          · have := hgap3 5 h5 3 h (by omega); omega
      have h5_in1 : 5 ∈ idxN w₁ := by
        rcases hp1_1 with h4 | h5
        · have := hgap3 4 h4 2 h2_in2 (by omega); omega
        · exact h5
      by_cases hd3_eq : d = 3
      · -- d = 3: l[2] has 4 distinct neighbors l[1], l[3], w₁, w₂!
        have hw1_2 : G.Adj (l[2]'(by omega)) w₁ := ((by simpa [show 2 < l.length by omega] using (Finset.mem_filter.mp h2_in1).2 : G.Adj w₁ (l[2]'(by omega)))).symm
        have hw2_2 : G.Adj (l[2]'(by omega)) w₂ := ((by simpa [show 2 < l.length by omega] using (Finset.mem_filter.mp h2_in2).2 : G.Adj w₂ (l[2]'(by omega)))).symm
        have hl21 : G.Adj (l[2]'(by omega)) (l[1]'(by omega)) := (List.isChain_iff_getElem.mp hc 1 (by omega)).symm
        have hl23 : G.Adj (l[2]'(by omega)) (l[3]'(by omega)) := List.isChain_iff_getElem.mp hc 2 (by omega)
        have hsub4 : ({l[1]'(by omega), l[3]'(by omega), w₁, w₂} : Finset V) ⊆ G.neighborFinset (l[2]'(by omega)) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [G.mem_neighborFinset]; rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have h13_ne : l[1]'(by omega) ≠ l[3]'(by omega) := fun e => by
          have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨1, by omega⟩) (a₂ := ⟨3, by omega⟩) e)
          dsimp at this; omega
        have h1w1 : l[1]'(by omega) ≠ w₁ := fun e => (hmemR w₁).mp hw1R (e ▸ List.getElem_mem (by omega))
        have h1w2 : l[1]'(by omega) ≠ w₂ := fun e => (hmemR w₂).mp hw2R (e ▸ List.getElem_mem (by omega))
        have h3w1 : l[3]'(by omega) ≠ w₁ := fun e => (hmemR w₁).mp hw1R (e ▸ List.getElem_mem (by omega))
        have h3w2 : l[3]'(by omega) ≠ w₂ := fun e => (hmemR w₂).mp hw2R (e ▸ List.getElem_mem (by omega))
        have hc4 : ({l[1]'(by omega), l[3]'(by omega), w₁, w₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [h13_ne, h1w1, h1w2]),
              Finset.card_insert_of_notMem (by simp [h3w1, h3w2]), Finset.card_pair hw12]
        have hle := Finset.card_le_card hsub4
        rw [hc4, show (G.neighborFinset (l[2]'(by omega))).card = d from hreg _] at hle; omega
      · -- d ≥ 4: idxN w₂ hits {6, 7}, distance ≤ 2 from 5 ∈ idxN w₁!
        have hp2_2 := no_consec_even_hits_pair 2 (d - 1) (idxN w₂) hS2_sub (hidxN_no_consec w₂ hw2R) hS2_card 2 (by omega)
        rcases hp2_2 with h6 | h7
        · have := hgap3 5 h5_in1 6 h6 (by omega); omega
        · have := hgap3 5 h5_in1 7 h7 (by omega); omega
    · -- Subcase 2a: w₁ ≁ w₂ -> unique gap g, either 3 twins or independent set X of size d + 3!
      have hgap_card : (Finset.range k \ (A ∪ B)).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub_union, Finset.card_range, Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
        omega
      obtain ⟨g, hg_eq⟩ := Finset.card_eq_one.mp hgap_card
      have hg_mem : g ∈ Finset.range k \ (A ∪ B) := by rw [hg_eq]; simp
      have hg_lt : g < k := Finset.mem_range.mp (Finset.mem_sdiff.mp hg_mem).1
      have hg_notAB : g ∉ A ∧ g ∉ B := by
        have h := (Finset.mem_sdiff.mp hg_mem).2
        exact ⟨fun hA => h (Finset.mem_union_left B hA), fun hB => h (Finset.mem_union_right A hB)⟩
      have hAB_cov : ∀ i < k, i ≠ g → i ∈ A ∨ i ∈ B := by
        intro i hi hig
        by_contra hnot
        have hm : i ∈ Finset.range k \ (A ∪ B) :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hi, fun hu => hnot (Finset.mem_union.mp hu)⟩
        rw [hg_eq, Finset.mem_singleton] at hm; exact hig hm
      have hNw_sub_l : ∀ w ∈ R, ∀ z ∈ G.neighborFinset w, z ∈ l := by
        intro w hw z hz
        by_contra hzl
        have hzR : z ∈ R := (hmemR z).mpr hzl
        rw [hReq] at hw hzR; simp only [Finset.mem_insert, Finset.mem_singleton] at hw hzR
        have hadj := (G.mem_neighborFinset _ _).mp hz
        rcases hw with rfl | rfl <;> rcases hzR with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact hadj12 hadj
        · exact hadj12 hadj.symm
        · exact G.loopless.irrefl _ hadj
      -- For each w ∈ R: either N(w) = N(l[0]) or N(w) = N(l[k])!
      have hw_twin : ∀ w ∈ R, G.neighborFinset w = G.neighborFinset (l[0]'(by omega)) ∨
          G.neighborFinset w = G.neighborFinset (l[k]'(by omega)) := by
        intro w hw
        by_cases hg_in : g ∈ idxN w
        · left
          have hg1_not : g + 1 ∉ idxN w := hidxN_no_consec w hw g hg_in
          have hsub0 : G.neighborFinset w ⊆ G.neighborFinset (l[0]'(by omega)) := by
            intro z hz
            obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l w hw z hz)
            have hj_in : j ∈ idxN w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
            have ⟨hj1, hjk⟩ := hidxN_sub w hw j hj_in
            have hjm1_ne_g : j - 1 ≠ g := fun e => hg1_not ((show j = g + 1 by omega) ▸ hj_in)
            have hjm1_A : j - 1 ∈ A := (hAB_cov (j - 1) (by omega) hjm1_ne_g).resolve_right (hidxN_notB w hw j hj_in)
            rw [G.mem_neighborFinset]
            have h0j : G.Adj (l[0]'(by omega)) (l[j - 1 + 1]'(by omega)) := by
              simpa [show j - 1 + 1 < l.length by omega] using (Finset.mem_filter.mp hjm1_A).2
            have hidx : l[j - 1 + 1]'(by omega) = l[j]'hjlt := by congr 1; omega
            rwa [hidx] at h0j
          exact Finset.eq_of_subset_of_card_le hsub0 (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])
        · right
          have hsubk : G.neighborFinset w ⊆ G.neighborFinset (l[k]'(by omega)) := by
            intro z hz
            obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l w hw z hz)
            have hj_in : j ∈ idxN w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
            have ⟨hj1, hjk⟩ := hidxN_sub w hw j hj_in
            have hj_ne_g : j ≠ g := fun e => hg_in (e ▸ hj_in)
            have hj_B : j ∈ B := (hAB_cov j hjk hj_ne_g).resolve_left (hidxN_notA w hw j hj_in)
            rw [G.mem_neighborFinset]
            simpa [show j < l.length by omega] using (Finset.mem_filter.mp hj_B).2
          exact Finset.eq_of_subset_of_card_le hsubk (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])
      have h0_ne_k : l[0]'(by omega) ≠ l[k]'(by omega) := fun e => by
        have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨0, by omega⟩) (a₂ := ⟨k, by omega⟩) e)
        dsimp at this; omega
      have h0_ne_w (w : V) (hw : w ∈ R) : l[0]'(by omega) ≠ w := fun e => (hmemR w).mp hw (e ▸ List.getElem_mem (by omega))
      have hk_ne_w (w : V) (hw : w ∈ R) : l[k]'(by omega) ≠ w := fun e => (hmemR w).mp hw (e ▸ List.getElem_mem (by omega))
      -- Helper for when N(u) = N(l[0]) and N(v) = N(l[k]) for {u, v} = R!
      have handle_split : ∀ (u v : V), u ≠ v → R = {u, v} →
          G.neighborFinset u = G.neighborFinset (l[0]'(by omega)) →
          G.neighborFinset v = G.neighborFinset (l[k]'(by omega)) →
          ∃ (x y : V) (p : G.Walk x y), p.IsHamiltonian := by
        intro u v huv hRuv hu0 hvk
        have huR : u ∈ R := by rw [hRuv]; simp
        have hvR : v ∈ R := by rw [hRuv]; simp
        have huv_not : ¬G.Adj u v := by
          intro h
          have : (u = w₁ ∧ v = w₂) ∨ (u = w₂ ∧ v = w₁) := by
            have h1 : u ∈ ({w₁, w₂} : Finset V) := hReq ▸ huR
            have h2 : v ∈ ({w₁, w₂} : Finset V) := hReq ▸ hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl huv
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl huv
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hadj12 h
          · exact hadj12 h.symm
        -- First check if N(l[0]) = N(l[k]) (then l[0], u, v are 3 twins!)
        by_cases h0k_twin : G.neighborFinset (l[0]'(by omega)) = G.neighborFinset (l[k]'(by omega))
        · exact ham_of_three_twins hconn hvt hreg hd3 hcard (h0_ne_w u huR) (h0_ne_w v hvR) huv hu0 (hvk.trans h0k_twin.symm)
        exfalso
        have hS1_eq_A : ∀ j : ℕ, j ∈ idxN u ↔ 1 ≤ j ∧ j < k ∧ j - 1 ∈ A := by
          intro j; constructor
          · intro hj
            have ⟨hj1, hjk⟩ := hidxN_sub u huR j hj
            have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hadj0 : G.Adj (l[0]'(by omega)) (l[j]'hjlt) :=
              (G.mem_neighborFinset _ _).mp (hu0 ▸ (G.mem_neighborFinset _ _).mpr (by simpa [hjlt] using (Finset.mem_filter.mp hj).2))
            refine ⟨hj1, hjk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
            simp only [show j - 1 + 1 < l.length by omega, dite_true]
            have hidx : l[j - 1 + 1]'(by omega) = l[j]'hjlt := by congr 1; omega
            rw [hidx]; exact hadj0
          · rintro ⟨hj1, hjk, hjm1A⟩
            have h0j : G.Adj (l[0]'(by omega)) (l[j - 1 + 1]'(by omega)) := by
              simpa [show j - 1 + 1 < l.length by omega] using (Finset.mem_filter.mp hjm1A).2
            have h0j' : G.Adj (l[0]'(by omega)) (l[j]'(by omega)) := by
              have hidx : l[j - 1 + 1]'(by omega) = l[j]'(by omega) := by congr 1; omega
              rwa [hidx] at h0j
            have huj : G.Adj u (l[j]'(by omega)) :=
              (G.mem_neighborFinset _ _).mp (hu0.symm ▸ (G.mem_neighborFinset _ _).mpr h0j')
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [show j < l.length by omega] using huj⟩
        have hS2_eq_B : idxN v = B := by
          ext j; constructor
          · intro hj
            have ⟨_, hjk⟩ := hidxN_sub v hvR j hj
            have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            have hkj : G.Adj (l[k]'(by omega)) (l[j]'hjlt) :=
              (G.mem_neighborFinset _ _).mp (hvk ▸ (G.mem_neighborFinset _ _).mpr (by simpa [hjlt] using (Finset.mem_filter.mp hj).2))
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk, by simpa [hjlt] using hkj⟩
          · intro hjB
            have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hjB).1
            have hkj : G.Adj (l[k]'(by omega)) (l[j]'(by omega)) := by
              simpa [show j < l.length by omega] using (Finset.mem_filter.mp hjB).2
            have hvj : G.Adj v (l[j]'(by omega)) :=
              (G.mem_neighborFinset _ _).mp (hvk.symm ▸ (G.mem_neighborFinset _ _).mpr hkj)
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa [show j < l.length by omega] using hvj⟩
        -- Because N(u) ≠ N(v), we MUST have g ∈ idxN u and g + 1 ∈ idxN v!
        have hg_in_u : g ∈ idxN u := by
          by_contra hnot
          have hsubk : G.neighborFinset u ⊆ G.neighborFinset (l[k]'(by omega)) := by
            intro z hz
            obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l u huR z hz)
            have hj_in : j ∈ idxN u := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
            have ⟨_, hjk⟩ := hidxN_sub u huR j hj_in
            have hj_B : j ∈ B := (hAB_cov j hjk (fun e => hnot (e ▸ hj_in))).resolve_left (hidxN_notA u huR j hj_in)
            rw [G.mem_neighborFinset]; simpa [hjlt] using (Finset.mem_filter.mp hj_B).2
          have huk : G.neighborFinset u = G.neighborFinset (l[k]'(by omega)) :=
            Finset.eq_of_subset_of_card_le hsubk (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])
          exact h0k_twin (hu0.symm.trans huk)
        have hg1_in_v : g + 1 ∈ idxN v := by
          by_contra hnot
          have hsub0 : G.neighborFinset v ⊆ G.neighborFinset (l[0]'(by omega)) := by
            intro z hz
            obtain ⟨j, hjlt, rfl⟩ := List.getElem_of_mem (hNw_sub_l v hvR z hz)
            have hj_in : j ∈ idxN v := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjlt, by simpa [hjlt] using (G.mem_neighborFinset _ _).mp hz⟩
            have ⟨hj1, hjk⟩ := hidxN_sub v hvR j hj_in
            have hjm1_ne_g : j - 1 ≠ g := fun e => hnot ((show j = g + 1 by omega) ▸ hj_in)
            have hjm1_A : j - 1 ∈ A := (hAB_cov (j - 1) (by omega) hjm1_ne_g).resolve_right (hidxN_notB v hvR j hj_in)
            rw [G.mem_neighborFinset]
            have h0j : G.Adj (l[0]'(by omega)) (l[j - 1 + 1]'(by omega)) := by
              simpa [show j - 1 + 1 < l.length by omega] using (Finset.mem_filter.mp hjm1_A).2
            have hidx : l[j - 1 + 1]'(by omega) = l[j]'hjlt := by congr 1; omega
            rwa [hidx] at h0j
          have hv0 : G.neighborFinset v = G.neighborFinset (l[0]'(by omega)) :=
            Finset.eq_of_subset_of_card_le hsub0 (by change G.degree _ ≤ G.degree _; rw [hreg, hreg])
          exact h0k_twin (hv0.symm.trans hvk)
        have hg1_in_B : g + 1 ∈ B := hS2_eq_B ▸ hg1_in_v
        have hS1_card : (idxN u).card = d := by
          have := hidxN_deg u huR
          have hz : (G.neighborFinset u ∩ R).card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
            (hmemR z).mp (Finset.mem_inter.mp hz).2 (hNw_sub_l u huR z (Finset.mem_inter.mp hz).1))
          omega
        -- Neither g + 1 nor g + 2 is in idxN u!
        have hg1_not_u : g + 1 ∉ idxN u := hidxN_no_consec u huR g hg_in_u
        have hg2_not_u : g + 2 ∉ idxN u := by
          intro h2
          have h1A := ((hS1_eq_A (g + 2)).mp h2).2.2
          have : g + 2 - 1 = g + 1 := by omega
          rw [this] at h1A
          exact Finset.disjoint_left.mp hdisj h1A hg1_in_B
        -- Split idxN u into L_u = {j ∈ idxN u | j ≤ g} and R_u = {j ∈ idxN u | j ≥ g + 3}
        let Lu := (idxN u).filter (fun j => j ≤ g)
        let Ru := (idxN u).filter (fun j => g + 3 ≤ j)
        have hLR_card : Lu.card + Ru.card = d := by
          have hdisjLR : Disjoint Lu Ru := Finset.disjoint_left.mpr fun j h1 h2 => by
            have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hunionLR : Lu ∪ Ru = idxN u := by
            ext j; simp only [Lu, Ru, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
            · intro hj
              by_cases hle : j ≤ g
              · exact Or.inl ⟨hj, hle⟩
              · have hne1 : j ≠ g + 1 := fun e => hg1_not_u (e ▸ hj)
                have hne2 : j ≠ g + 2 := fun e => hg2_not_u (e ▸ hj)
                exact Or.inr ⟨hj, by omega⟩
          rw [← Finset.card_union_of_disjoint hdisjLR, hunionLR, hS1_card]
        have hg_pos : 1 ≤ g := (hidxN_sub u huR g hg_in_u).1
        have hg_lt2d : g < 2 * d := by
          have := (hidxN_sub v hvR (g + 1) hg1_in_v).2; omega
        -- g MUST be odd! (If g = 2*q, Lu ≤ q and Ru ≤ d - q - 1 -> d ≤ d - 1!)
        have hg_odd : g % 2 = 1 := by
          by_contra heven
          have hg2 : g = 2 * (g / 2) := by omega
          let q := g / 2
          have hLu_le : Lu.card ≤ q := card_no_consec_even_le 1 q Lu
            (fun j hj => by have ⟨h1, _⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2; omega)
            (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
          have hRu_le : Ru.card ≤ d - q - 1 := card_no_consec_even_le (g + 3) (d - q - 1) Ru
            (fun j hj => by have ⟨_, h2⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h1 := (Finset.mem_filter.mp hj).2; omega)
            (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
          omega
        let q := g / 2
        have hg_eq_q : g = 2 * q + 1 := by omega
        have hLu_le : Lu.card ≤ q + 1 := card_no_consec_odd_le 1 q Lu
          (fun j hj => by have ⟨h1, _⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2; omega)
          (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
        have hRu_le : Ru.card ≤ d - q - 1 := by
          by_cases hqtop : d ≤ q + 1
          · have hemp : Ru = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
              have ⟨_, h2⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1
              have h1 := (Finset.mem_filter.mp hj).2; omega
            rw [hemp, Finset.card_empty]; omega
          · have := card_no_consec_odd_le (g + 3) (d - q - 2) Ru
              (fun j hj => by have ⟨_, h2⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h1 := (Finset.mem_filter.mp hj).2; omega)
              (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
            omega
        have hLu_eq : Lu.card = q + 1 := by omega
        have hRu_eq : Ru.card = d - q - 1 := by omega
        have hLu_all : ∀ t ≤ q, 1 + 2 * t ∈ idxN u := fun t ht =>
          (Finset.mem_filter.mp (no_consec_odd_eq 1 q Lu
            (fun j hj => by have ⟨h1, _⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h2 := (Finset.mem_filter.mp hj).2; omega)
            (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
            hLu_eq t ht)).1
        have hRu_all : ∀ t, g + 3 + 2 * t ≤ 2 * d → g + 3 + 2 * t ∈ idxN u := by
          intro t ht
          have hqtop : q + 2 ≤ d := by omega
          exact (Finset.mem_filter.mp (no_consec_odd_eq (g + 3) (d - q - 2) Ru
            (fun j hj => by have ⟨_, h2⟩ := hidxN_sub u huR j (Finset.mem_filter.mp hj).1; have h1 := (Finset.mem_filter.mp hj).2; omega)
            (fun j hj hj1 => hidxN_no_consec u huR j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj1).1)
            (by omega) t (by omega))).1
        -- Exact membership in A and B!
        have hA_char : ∀ a < k, ((a < g ∧ a % 2 = 0) ∨ (g < a ∧ a % 2 = 1)) → a ∈ A := by
          intro a ha hcase
          rcases hcase with ⟨hltg, hev⟩ | ⟨hgtg, hodd⟩
          · have hm := hLu_all (a / 2) (by omega)
            have h1 := ((hS1_eq_A (1 + 2 * (a / 2))).mp hm).2.2
            have : 1 + 2 * (a / 2) - 1 = a := by omega
            rwa [this] at h1
          · have hm := hRu_all ((a - g - 2) / 2) (by omega)
            have h1 := ((hS1_eq_A (g + 3 + 2 * ((a - g - 2) / 2))).mp hm).2.2
            have : g + 3 + 2 * ((a - g - 2) / 2) - 1 = a := by omega
            rwa [this] at h1
        have h2d_inB : 2 * d ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          simp only [show 2 * d < l.length by omega, dite_true]
          have hstep := List.isChain_iff_getElem.mp hc (2 * d) (by omega)
          have hidx : l[2 * d + 1]'(by omega) = l[k]'(by omega) := by congr 1; omega
          rw [hidx] at hstep; exact hstep.symm⟩
        have hB_char : ∀ b < k, ((b < g ∧ b % 2 = 1) ∨ (g < b ∧ b % 2 = 0)) → b ∈ B := by
          intro b hb hcase
          have hb_ne_g : b ≠ g := by rcases hcase with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
          by_cases hb2d : b = 2 * d
          · subst hb2d; exact h2d_inB
          refine (hAB_cov b hb hb_ne_g).resolve_left fun hbA => ?_
          rcases hcase with ⟨hltg, hodd⟩ | ⟨hgtg, hev⟩
          · have h1 := (hS1_eq_A (b + 1)).mpr ⟨by omega, by omega, by simpa using hbA⟩
            have h0 := hLu_all (b / 2) (by omega)
            have heq : 1 + 2 * (b / 2) + 1 = b + 1 := by omega
            rw [← heq] at h1
            exact hidxN_no_consec u huR (1 + 2 * (b / 2)) h0 h1
          · by_cases hbg1 : b = g + 1
            · subst hbg1; exact Finset.disjoint_left.mp hdisj hbA hg1_in_B
            · have h1 := (hS1_eq_A (b + 1)).mpr ⟨by omega, by omega, by simpa using hbA⟩
              have h0 := hRu_all ((b - g - 3) / 2) (by omega)
              have heq : g + 3 + 2 * ((b - g - 3) / 2) + 1 = b + 1 := by omega
              rw [← heq] at h1
              exact hidxN_no_consec u huR (g + 3 + 2 * ((b - g - 3) / 2)) h0 h1
        -- Build independent set X = {u, v} ∪ {l[a] : (a < g ∧ a even) ∨ (g < a ≤ k ∧ a odd)} of size d + 3!
        let Xidx : Finset ℕ := (Finset.range l.length).filter fun a => (a < g ∧ a % 2 = 0) ∨ (g < a ∧ a % 2 = 1)
        have hXidx_card : Xidx.card = d + 1 := by
          let X1 := (Finset.range (q + 1)).image (fun t => 2 * t)
          let X2 := (Finset.range (d - q)).image (fun t => g + 2 + 2 * t)
          have hdisjX : Disjoint X1 X2 := Finset.disjoint_left.mpr fun x h1 h2 => by
            obtain ⟨t1, ht1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨t2, ht2, heq⟩ := Finset.mem_image.mp h2
            have := Finset.mem_range.mp ht1; omega
          have hXeq : Xidx = X1 ∪ X2 := by
            ext a; simp only [Xidx, X1, X2, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
            constructor
            · rintro ⟨ha, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
              · exact Or.inl ⟨a / 2, by omega, by omega⟩
              · exact Or.inr ⟨(a - g - 2) / 2, by omega, by omega⟩
            · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
              · exact ⟨by omega, Or.inl ⟨by omega, by omega⟩⟩
              · exact ⟨by omega, Or.inr ⟨by omega, by omega⟩⟩
          rw [hXeq, Finset.card_union_of_disjoint hdisjX,
              Finset.card_image_of_injective _ (fun x y h => by omega),
              Finset.card_image_of_injective _ (fun x y h => by omega),
              Finset.card_range, Finset.card_range]
          omega
        let Xl : Finset V := Xidx.attach.image fun x => l[x.1]'(Finset.mem_range.mp (Finset.mem_filter.mp x.2).1)
        have hXl_card : Xl.card = d + 1 := by
          rw [Finset.card_image_of_injective, Finset.card_attach, hXidx_card]
          intro x y hxy
          have h1 := Finset.mem_range.mp (Finset.mem_filter.mp x.2).1
          have h2 := Finset.mem_range.mp (Finset.mem_filter.mp y.2).1
          have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨x.1, h1⟩) (a₂ := ⟨y.1, h2⟩) hxy)
          dsimp at this; exact Subtype.ext this
        have hu_notXl : u ∉ Xl := fun h => by obtain ⟨x, _, hxe⟩ := Finset.mem_image.mp h; exact (hmemR u).mp huR (hxe ▸ List.getElem_mem _)
        have hv_notXl : v ∉ Xl := fun h => by obtain ⟨x, _, hxe⟩ := Finset.mem_image.mp h; exact (hmemR v).mp hvR (hxe ▸ List.getElem_mem _)
        let X : Finset V := insert u (insert v Xl)
        have hX_card : X.card = d + 3 := by
          rw [Finset.card_insert_of_notMem (by simp [huv, hu_notXl]), Finset.card_insert_of_notMem hv_notXl, hXl_card]
        have hX_ind : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y := by
          have hnot_u_X : ∀ a (ha : a ∈ Xidx), ¬G.Adj u (l[a]'(Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) := by
            intro a ha hadj
            have hcond := (Finset.mem_filter.mp ha).2
            have ha_in : a ∈ idxN u := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, by simpa [Finset.mem_range.mp (Finset.mem_filter.mp ha).1] using hadj⟩
            rcases hcond with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha1 : 1 ≤ a := (hidxN_sub u huR a ha_in).1
              have hprev := hLu_all ((a - 1) / 2) (by omega)
              have heq : 1 + 2 * ((a - 1) / 2) + 1 = a := by omega
              rw [← heq] at ha_in
              exact hidxN_no_consec u huR (1 + 2 * ((a - 1) / 2)) hprev ha_in
            · have hak : a < k := (hidxN_sub u huR a ha_in).2
              by_cases hag2 : a = g + 2
              · exact hg2_not_u (hag2 ▸ ha_in)
              · have hprev := hRu_all ((a - g - 4) / 2) (by omega)
                have heq : g + 3 + 2 * ((a - g - 4) / 2) + 1 = a := by omega
                rw [← heq] at ha_in
                exact hidxN_no_consec u huR (g + 3 + 2 * ((a - g - 4) / 2)) hprev ha_in
          have hnot_v_X : ∀ a (ha : a ∈ Xidx), ¬G.Adj v (l[a]'(Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) := by
            intro a ha hadj
            have hcond := (Finset.mem_filter.mp ha).2
            have ha_in : a ∈ idxN v := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, by simpa [Finset.mem_range.mp (Finset.mem_filter.mp ha).1] using hadj⟩
            have haB : a ∈ B := hS2_eq_B ▸ ha_in
            have hak : a < k := Finset.mem_range.mp (Finset.mem_filter.mp haB).1
            exact Finset.disjoint_left.mp hdisj (hA_char a hak hcond) haB
          have hnot_XX : ∀ a b (ha : a ∈ Xidx) (hb : b ∈ Xidx), a < b →
              ¬G.Adj (l[a]'(Finset.mem_range.mp (Finset.mem_filter.mp ha).1)) (l[b]'(Finset.mem_range.mp (Finset.mem_filter.mp hb).1)) := by
            intro a b ha hb hab hch
            have hca := (Finset.mem_filter.mp ha).2
            have hcb := (Finset.mem_filter.mp hb).2
            have hblt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            have hab2 : a + 1 < b := by rcases hca with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hcb with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
            have haA : a ∈ A := hA_char a (by omega) hca
            have hb1B : b - 1 ∈ B := hB_char (b - 1) (by omega) (by rcases hcb with ⟨_, _⟩ | ⟨_, _⟩; exact Or.inl ⟨by omega, by omega⟩; exact Or.inr ⟨by omega, by omega⟩)
            have h0a1 : G.Adj (l[0]'(by omega)) (l[a + 1]'(by omega)) := by
              simpa [show a + 1 < l.length by omega] using (Finset.mem_filter.mp haA).2
            have hkb1 : G.Adj (l[k]'(by omega)) (l[b - 1]'(by omega)) := by
              simpa [show b - 1 < l.length by omega] using (Finset.mem_filter.mp hb1B).2
            obtain ⟨c, hce, hclen, hcc, hcnd, hcl⟩ := cycle_of_chord hc hnd a b hab2 hblt h0a1 hkb1 hch
            have := cycle_length_eq_card hconn hce hcc hcnd hcl (fun l' hc' hnd' => hclen.symm ▸ hmax l' hc' hnd')
            omega
          intro x hx y hy hadj
          simp only [X, Finset.mem_insert] at hx hy
          rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
          · exact G.loopless.irrefl _ hadj
          · exact huv_not hadj
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact hnot_u_X a.1 a.2 hadj
          · exact huv_not hadj.symm
          · exact G.loopless.irrefl _ hadj
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy; exact hnot_v_X a.1 a.2 hadj
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hnot_u_X a.1 a.2 hadj.symm
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact hnot_v_X a.1 a.2 hadj.symm
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
            by_cases hlt' : a.1 < b.1
            · exact hnot_XX a.1 b.1 a.2 b.2 hlt' hadj
            · by_cases heq' : a.1 = b.1
              · have : l[a.1]'(Finset.mem_range.mp (Finset.mem_filter.mp a.2).1) =
                       l[b.1]'(Finset.mem_range.mp (Finset.mem_filter.mp b.2).1) := by congr 1
                exact G.loopless.irrefl _ (this ▸ hadj)
              · exact hnot_XX b.1 a.1 b.2 a.2 (by omega) hadj.symm
        have hbd := (indep_set_bound_and_bipartite hreg (by omega) X hX_ind).1
        omega
      -- Check the 4 twin combinations
      rcases hw_twin w₁ hw1R with h1_0 | h1_k <;> rcases hw_twin w₂ hw2R with h2_0 | h2_k
      · exact ham_of_three_twins hconn hvt hreg hd3 hcard (h0_ne_w w₁ hw1R) (h0_ne_w w₂ hw2R) hw12 h1_0 h2_0
      · exact handle_split w₁ w₂ hw12 hReq h1_0 h2_k
      · exact handle_split w₂ w₁ hw12.symm (by rw [hReq, Finset.pair_comm]) h2_0 h1_k
      · exact ham_of_three_twins hconn hvt hreg hd3 hcard (hk_ne_w w₁ hw1R) (hk_ne_w w₂ hw2R) hw12 h1_k h2_k
  · -- ============ CASE 3: |R| = 1, k = 2d + 2, L = 2d + 3 ============
    exfalso
    have hR1 : R.card = 1 := by omega
    obtain ⟨w, hReq⟩ := Finset.card_eq_one.mp hR1
    have hwR : w ∈ R := by rw [hReq]; simp
    have hwnot : w ∉ l := (hmemR w).mp hwR
    have hwR0 : (G.neighborFinset w ∩ R).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)
      have ⟨hzN, hzR⟩ := Finset.mem_inter.mp hz
      rw [hReq, Finset.mem_singleton] at hzR; subst hzR
      exact G.loopless.irrefl _ ((G.mem_neighborFinset _ _).mp hzN)
    have hS_card : (idxN w).card = d := by have := hidxN_deg w hwR; omega
    -- Independent set I = {w, l[0]} ∪ {l[j + 1] : j ∈ idxN w} has size d + 2!
    let I_shift : Finset V := (idxN w).attach.image fun x =>
      l[x.1 + 1]'(by have := hidxN_sub w hwR x.1 x.2; omega)
    have hIshift_card : I_shift.card = d := by
      rw [Finset.card_image_of_injective, Finset.card_attach, hS_card]
      intro x y hxy
      have h1 : x.1 + 1 < l.length := by have := hidxN_sub w hwR x.1 x.2; omega
      have h2 : y.1 + 1 < l.length := by have := hidxN_sub w hwR y.1 y.2; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨x.1 + 1, h1⟩) (a₂ := ⟨y.1 + 1, h2⟩) hxy)
      dsimp at this; exact Subtype.ext (by omega)
    have hw_not_shift : w ∉ I_shift := by
      intro h; obtain ⟨x, _, hxe⟩ := Finset.mem_image.mp h
      exact hwnot (hxe ▸ List.getElem_mem _)
    have h0_not_shift : l[0]'(by omega) ∉ I_shift := by
      intro h; obtain ⟨x, _, hxe⟩ := Finset.mem_image.mp h
      have h1 : x.1 + 1 < l.length := by have := hidxN_sub w hwR x.1 x.2; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨x.1 + 1, h1⟩) (a₂ := ⟨0, by omega⟩) hxe)
      dsimp at this; omega
    have hw_ne0 : w ≠ l[0]'(by omega) := fun e => hwnot (e ▸ List.getElem_mem (by omega))
    let I : Finset V := insert w (insert (l[0]'(by omega)) I_shift)
    have hI_card : I.card = d + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hw_ne0, hw_not_shift]),
          Finset.card_insert_of_notMem h0_not_shift, hIshift_card]
    have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y := by
      intro x hx y hy hadj
      simp only [I, Finset.mem_insert] at hx hy
      have hnot_w_s : ∀ u ∈ I_shift, ¬G.Adj w u := by
        intro u hu hwu
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        have ha1 : a.1 + 1 < l.length := by have := hidxN_sub w hwR a.1 a.2; omega
        exact hidxN_no_consec w hwR a.1 a.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha1, by simpa [ha1] using hwu⟩)
      have hnot_0_s : ∀ u ∈ I_shift, ¬G.Adj (l[0]'(by omega)) u := by
        intro u hu h0u
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
        have ⟨_, hak⟩ := hidxN_sub w hwR a.1 a.2
        exact hidxN_notA w hwR a.1 a.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hak, by simpa [show a.1 + 1 < l.length by omega] using h0u⟩)
      rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
      · exact G.loopless.irrefl _ hadj
      · exact (hnot_ends x hwR).1 hadj
      · exact hnot_w_s y hy hadj
      · exact (hnot_ends y hwR).1 hadj.symm
      · exact G.loopless.irrefl _ hadj
      · exact hnot_0_s y hy hadj
      · exact hnot_w_s x hx hadj.symm
      · exact hnot_0_s x hx hadj.symm
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
        have ha1 : a.1 + 1 < l.length := by have := hidxN_sub w hwR a.1 a.2; omega
        have hb1 : b.1 + 1 < l.length := by have := hidxN_sub w hwR b.1 b.2; omega
        have hwa : G.Adj w (l[a.1]'(by omega)) := by simpa [show a.1 < l.length by omega] using (Finset.mem_filter.mp a.2).2
        have hwb : G.Adj w (l[b.1]'(by omega)) := by simpa [show b.1 < l.length by omega] using (Finset.mem_filter.mp b.2).2
        have hab : a.1 ≠ b.1 := fun e => G.loopless.irrefl _ (by
          have : l[a.1 + 1]'ha1 = l[b.1 + 1]'hb1 := by congr 1; omega
          exact this ▸ hadj)
        by_cases hlt' : a.1 < b.1
        · obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_mid_rev hc hnd hwnot a.1 b.1 hlt' hb1 hwa hwb hadj
          have := hmax l' hl'c hl'nd; omega
        · obtain ⟨l', hl'len, hl'c, hl'nd⟩ := splice_mid_rev hc hnd hwnot b.1 a.1 (by omega) ha1 hwb hwa hadj.symm
          have := hmax l' hl'c hl'nd; omega
    -- Since 2 * |I| = 2d + 4 = |V|, Iᶜ is ALSO an independent set!
    have hIc_ind := (indep_set_bound_and_bipartite hreg (by omega) I hI_ind).2 (by omega)
    -- Along path l, even indices lie in I and odd indices lie in Iᶜ!
    have hparity : ∀ i (hi : i < l.length), if i % 2 = 0 then l[i]'hi ∈ I else l[i]'hi ∈ Iᶜ := by
      intro i
      induction i with
      | zero => intro _; simp [I]
      | succ m ih =>
        intro hm1
        have hprev := ih (by omega)
        have hadj : G.Adj (l[m]'(by omega)) (l[m + 1]'hm1) := List.isChain_iff_getElem.mp hc m hm1
        by_cases hme : m % 2 = 0
        · have hodd : (m + 1) % 2 ≠ 0 := by omega
          simp only [hme, ↓reduceIte] at hprev
          simp only [hodd, ↓reduceIte, Finset.mem_compl]
          intro hmem; exact hI_ind _ hprev _ hmem hadj
        · have heven : (m + 1) % 2 = 0 := by omega
          simp only [hme, ↓reduceIte] at hprev
          simp only [heven, ↓reduceIte]
          by_contra hnot
          exact hIc_ind _ hprev _ (Finset.mem_compl.mpr hnot) hadj
    -- All d + 2 even vertices {l[0], l[2], ..., l[2d+2]} PLUS w lie in I -> |I| ≥ d + 3!
    let E : Finset V := (Finset.range (d + 2)).attach.image fun t =>
      l[2 * t.1]'(by have := Finset.mem_range.mp t.2; omega)
    have hE_card : E.card = d + 2 := by
      rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
      intro x y hxy
      have h1 : 2 * x.1 < l.length := by have := Finset.mem_range.mp x.2; omega
      have h2 : 2 * y.1 < l.length := by have := Finset.mem_range.mp y.2; omega
      have := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd (a₁ := ⟨2 * x.1, h1⟩) (a₂ := ⟨2 * y.1, h2⟩) hxy)
      dsimp at this; exact Subtype.ext (by omega)
    have hE_sub : insert w E ⊆ I := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxE
      · exact Finset.mem_insert_self x _
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxE
        have h1 : 2 * t.1 < l.length := by have := Finset.mem_range.mp t.2; omega
        have hp := hparity (2 * t.1) h1
        simpa [Nat.mul_mod_right] using hp
    have hw_notE : w ∉ E := fun h => by
      obtain ⟨t, _, hte⟩ := Finset.mem_image.mp h
      exact hwnot (hte ▸ List.getElem_mem _)
    have hle := Finset.card_le_card hE_sub
    rw [Finset.card_insert_of_notMem hw_notE, hE_card, hI_card] at hle
    omega

end BaseHelpers

end OMA.OpgHam2d4

theorem OMA.solution :
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R2_H1_R1.H1 := by
  intro V _ _ G _ _ _ hconn hvt hdeg
  classical
  obtain ⟨u₀⟩ := hconn.nonempty
  set d := (G.neighborSet u₀).ncard
  have hreg : G.IsRegularOfDegree d := OMA.OpgHam2d4.isRegular_of_vt hvt u₀
  obtain ⟨hd3, hcard⟩ := hdeg u₀
  exact OMA.OpgHam2d4.ham_of_two_mul_deg_add_four hconn hvt hreg hd3 hcard
