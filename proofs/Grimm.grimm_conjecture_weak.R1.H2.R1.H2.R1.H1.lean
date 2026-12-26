import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H2.R1.H2.R1.H1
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

private def logs301 : List ℕ :=
  [
   1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6,
   6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
   7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8,
   8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 9, 9, 9,
   9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
   9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9,
   9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 10, 10,
   10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10,
   10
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

private lemma check_steps (i : ℕ) (hi : i < 301) : CheckStep i := by
  by_cases h0 : i < 50
  · have := cs_0 i h0; simpa using this
  · by_cases h1 : i < 100
    · have := cs_1 (i - 50) (by omega); rwa [show 50 + (i - 50) = i by omega] at this
    · by_cases h2 : i < 150
      · have := cs_2 (i - 100) (by omega); rwa [show 100 + (i - 100) = i by omega] at this
      · by_cases h3 : i < 200
        · have := cs_3 (i - 150) (by omega); rwa [show 150 + (i - 150) = i by omega] at this
        · by_cases h4 : i < 250
          · have := cs_4 (i - 200) (by omega); rwa [show 200 + (i - 200) = i by omega] at this
          · have := cs_5 (i - 250) (by omega); rwa [show 250 + (i - 250) = i by omega] at this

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

private abbrev CheckGrimm (j : ℕ) : Prop :=
  let p := primes302.getD j 0
  let q := primes302.getD (j + 1) 0
  let L := logs301.getD j 0
  2 ^ L ≤ p + 1 ∧ (q - p < 9 ∨ (q - p - 1) ^ 2 ≤ L ^ 5)

private lemma cg_0 : ∀ k < 50, CheckGrimm (0 + k) := by decide +kernel
private lemma cg_1 : ∀ k < 50, CheckGrimm (50 + k) := by decide +kernel
private lemma cg_2 : ∀ k < 50, CheckGrimm (100 + k) := by decide +kernel
private lemma cg_3 : ∀ k < 50, CheckGrimm (150 + k) := by decide +kernel
private lemma cg_4 : ∀ k < 50, CheckGrimm (200 + k) := by decide +kernel
private lemma cg_5 : ∀ k < 51, CheckGrimm (250 + k) := by decide +kernel

private lemma check_grimm (j : ℕ) (hj : j ≤ 300) : CheckGrimm j := by
  by_cases h0 : j < 50
  · have := cg_0 j h0; simpa using this
  · by_cases h1 : j < 100
    · have := cg_1 (j - 50) (by omega); rwa [show 50 + (j - 50) = j by omega] at this
    · by_cases h2 : j < 150
      · have := cg_2 (j - 100) (by omega); rwa [show 100 + (j - 100) = j by omega] at this
      · by_cases h3 : j < 200
        · have := cg_3 (j - 150) (by omega); rwa [show 150 + (j - 150) = j by omega] at this
        · by_cases h4 : j < 250
          · have := cg_4 (j - 200) (by omega); rwa [show 200 + (j - 200) = j by omega] at this
          · have := cg_5 (j - 250) (by omega); rwa [show 250 + (j - 250) = j by omega] at this

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H2_R1_H2_R1.H1 := by
  intro j hj hgap
  rw [nth_eq_primes302 j (by omega), nth_eq_primes302 (j + 1) (by omega)] at hgap ⊢
  have hcg := check_grimm j hj
  dsimp only [CheckGrimm] at hcg
  rcases hcg with ⟨hpow, hlt | hineq⟩
  · omega
  · have hlog : logs301.getD j 0 ≤ Nat.log 2 (primes302.getD j 0 + 1) :=
      Nat.le_log_of_pow_le (by omega) hpow
    exact le_trans hineq (Nat.pow_le_pow_left hlog 5)

-- retrigger CI after checker setup fault

-- retrigger CI after GitHub infra fault
