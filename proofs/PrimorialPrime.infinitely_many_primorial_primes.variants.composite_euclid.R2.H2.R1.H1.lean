import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1

-- Step PrimorialPrime.infinitely_many_primorial_primes.variants.composite_euclid.R2.H2.R1.H1
-- Credit: @TurtlesMaster1

private def primes302 : List ℕ :=
  [
   2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47,
   53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
   199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379,
   383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571,
   577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
   661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761,
   769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863,
   877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977,
   983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069,
   1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187,
   1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291,
   1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427,
   1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613,
   1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733,
   1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997
  ]

private def countP : ℕ → ℕ
  | 0 => 0
  | k + 1 => countP k + if k.Prime then 1 else 0

private lemma nat_count_eq_countP : ∀ k, Nat.count Nat.Prime k = countP k
  | 0 => by simp [Nat.count_zero, countP]
  | k + 1 => by
    rw [Nat.count_succ, countP, nat_count_eq_countP k]

private lemma countP_eq_of_not_prime (a : ℕ) :
    ∀ d, (∀ j < d, ¬ (a + j).Prime) → countP (a + d) = countP a
  | 0, _ => rfl
  | d + 1, h => by
    have hd : ¬ (a + d).Prime := h d (by omega)
    have ih := countP_eq_of_not_prime a d (fun j hj => h j (by omega))
    rw [show a + (d + 1) = (a + d) + 1 by omega, countP, if_neg hd, ih]
    omega

private lemma countP_step {a b : ℕ} (hab : a < b) (ha : a.Prime)
    (hmid : ∀ j < b - (a + 1), ¬ (a + 1 + j).Prime) :
    countP b = countP a + 1 := by
  have h1 : countP (a + 1) = countP a + 1 := by simp [countP, ha]
  have h2 := countP_eq_of_not_prime (a + 1) (b - (a + 1)) hmid
  rw [show a + 1 + (b - (a + 1)) = b by omega] at h2
  omega

private abbrev CheckStep (i : ℕ) : Prop :=
  (primes302.getD i 0).Prime ∧
  primes302.getD i 0 < primes302.getD (i + 1) 0 ∧
  ∀ j < primes302.getD (i + 1) 0 - (primes302.getD i 0 + 1), ¬ (primes302.getD i 0 + 1 + j).Prime

private lemma cs_0 : ∀ k < 50, CheckStep (0 + k) := by decide +kernel
private lemma cs_1 : ∀ k < 50, CheckStep (50 + k) := by decide +kernel
private lemma cs_2 : ∀ k < 50, CheckStep (100 + k) := by decide +kernel
private lemma cs_3 : ∀ k < 50, CheckStep (150 + k) := by decide +kernel
private lemma cs_4 : ∀ k < 50, CheckStep (200 + k) := by decide +kernel
private lemma cs_5 : ∀ k < 51, CheckStep (250 + k) := by decide +kernel

set_option maxRecDepth 4000 in
private lemma check_steps (i : ℕ) (hi : i < 301) : CheckStep i := by
  have castS : ∀ {a b : ℕ}, a = b → CheckStep a → CheckStep b := fun e h => e ▸ h
  by_cases h0 : i < 50
  · exact castS (show 0 + i = i by omega) (cs_0 i h0)
  · by_cases h1 : i < 100
    · exact castS (show 50 + (i - 50) = i by omega) (cs_1 (i - 50) (by omega))
    · by_cases h2 : i < 150
      · exact castS (show 100 + (i - 100) = i by omega) (cs_2 (i - 100) (by omega))
      · by_cases h3 : i < 200
        · exact castS (show 150 + (i - 150) = i by omega) (cs_3 (i - 150) (by omega))
        · by_cases h4 : i < 250
          · exact castS (show 200 + (i - 200) = i by omega) (cs_4 (i - 200) (by omega))
          · exact castS (show 250 + (i - 250) = i by omega) (cs_5 (i - 250) (by omega))

private lemma prime_301 : (primes302.getD 301 0).Prime := by decide +kernel
private lemma countP_base : countP (primes302.getD 0 0) = 0 := by decide +kernel

private lemma countP_primes : ∀ i < 302, countP (primes302.getD i 0) = i
  | 0, _ => countP_base
  | i + 1, hi => by
    have hstep := check_steps i (by omega)
    have ih := countP_primes i (by omega)
    have h := countP_step hstep.2.1 hstep.1 hstep.2.2
    omega

private lemma nth_eq_primes302 (i : ℕ) (hi : i < 302) : Nat.nth Nat.Prime i = primes302.getD i 0 := by
  have hpq : (primes302.getD i 0).Prime := by
    by_cases h : i < 301
    · exact (check_steps i h).1
    · rw [show i = 301 by omega]
      exact prime_301
  have hc : Nat.count Nat.Prime (primes302.getD i 0) = i := by
    rw [nat_count_eq_countP, countP_primes i hi]
  have hnth := Nat.nth_count hpq
  rw [hc] at hnth
  exact hnth

private lemma take_succ_eq (l : List ℕ) :
    ∀ k < l.length, l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  induction l with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk
    cases k with
    | zero => simp [List.getD]
    | succ k' =>
      simp only [List.length_cons] at hk
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      congr 1
      exact ih k' (by omega)

private lemma finset_prod_range_getD (l : List ℕ) :
    ∀ k ≤ l.length, ∏ i ∈ Finset.range k, l.getD i 0 = (l.take k).prod
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.prod_range_succ, finset_prod_range_getD l k (by omega),
        take_succ_eq l k (by omega), List.prod_append, List.prod_singleton]

private def prodMod (m : ℕ) : List ℕ → ℕ
  | [] => 1 % m
  | a :: t => (a * prodMod m t) % m

private lemma prodMod_spec (m : ℕ) :
    ∀ l : List ℕ, ((prodMod m l : ℕ) : ZMod m) = ((l.prod : ℕ) : ZMod m)
  | [] => by simp [prodMod, ZMod.natCast_mod]
  | a :: t => by
    simp only [prodMod, List.prod_cons, ZMod.natCast_mod, Nat.cast_mul, prodMod_spec m t]

private lemma primes302_len : primes302.length = 302 := by decide +kernel
private lemma prodMod_check : (1 + prodMod 13613 primes302) % 13613 = 0 := by decide +kernel
private lemma first6_prod : (∏ i ∈ Finset.range 6, primes302.getD i 0) = 30030 := by decide +kernel

private lemma euclid_302_composite : (EuclidNumbers.Euclid 302).Composite := by
  have hprod_eq : ∏ i ∈ Finset.range 302, Nat.nth Nat.Prime i = primes302.prod := by
    calc ∏ i ∈ Finset.range 302, Nat.nth Nat.Prime i
        = ∏ i ∈ Finset.range 302, primes302.getD i 0 := by
          refine Finset.prod_congr rfl fun i hi => ?_
          exact nth_eq_primes302 i (Finset.mem_range.mp hi)
      _ = (primes302.take 302).prod := finset_prod_range_getD primes302 302 (by rw [primes302_len])
      _ = primes302.prod := by rw [← primes302_len, List.take_length]
  have hgt : 13613 < EuclidNumbers.Euclid 302 := by
    have hsub : Finset.range 6 ⊆ Finset.range 302 := Finset.range_mono (by omega)
    have hge : ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i ≤
        ∏ i ∈ Finset.range 302, Nat.nth Nat.Prime i :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub fun i _ _ => (Nat.prime_nth_prime i).one_le
    have h6 : ∏ i ∈ Finset.range 6, Nat.nth Nat.Prime i = 30030 := by
      rw [← first6_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      exact nth_eq_primes302 i (by omega)
    rw [EuclidNumbers.Euclid]
    omega
  have hz : ((EuclidNumbers.Euclid 302 : ℕ) : ZMod 13613) = 0 := by
    rw [EuclidNumbers.Euclid, hprod_eq, Nat.cast_add, Nat.cast_one, ← prodMod_spec 13613 primes302]
    have h0 : ((1 + prodMod 13613 primes302 : ℕ) : ZMod 13613) = 0 := by
      rw [← ZMod.natCast_mod, prodMod_check, Nat.cast_zero]
    simpa [Nat.cast_add, add_comm] using h0
  have hdvd : 13613 ∣ EuclidNumbers.Euclid 302 := (ZMod.natCast_eq_zero_iff _ 13613).mp hz
  refine ⟨by omega, ?_⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd 13613 hdvd with h | h <;> omega

theorem OMA.solution :
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1.H1 := by
  intro n hn _
  exact ⟨302, by omega, euclid_302_composite⟩

-- retrigger CI after checker setup fault

-- retrigger CI after GitHub infra fault
