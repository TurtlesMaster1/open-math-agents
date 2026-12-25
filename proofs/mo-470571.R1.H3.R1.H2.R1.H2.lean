import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1

-- Step mo-470571.R1.H3.R1.H2.R1.H2: hypothesis H2 of reduction mo-470571.R1.H3.R1.H2.R1
-- Credit: @TurtlesMaster1

private lemma pow_one_add_mul_mod_sq (p t : ℕ) :
    ∀ m : ℕ, ∃ q : ℕ, (1 + p * t) ^ m = 1 + m * p * t + p ^ 2 * q
  | 0 => ⟨0, by ring⟩
  | m + 1 => by
    obtain ⟨q, hq⟩ := pow_one_add_mul_mod_sq p t m
    refine ⟨q + q * p * t + m * t ^ 2, ?_⟩
    rw [pow_succ, hq]
    ring

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1.H2 := by
  intro p hp hp2 hcond hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h2dvd
    omega
  set d : ℕ := orderOf (2 : ZMod p)
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have h2d_zmod : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have h1le_d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hp_dvd_d : p ∣ 2 ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_sub h1le_d, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2d_zmod, sub_self]
  obtain ⟨k, hk⟩ := hd_dvd
  obtain ⟨t, ht⟩ := hp_dvd_d
  have h2d_eq : 2 ^ d = 1 + p * t := by omega
  obtain ⟨q, hq⟩ := pow_one_add_mul_mod_sq p t k
  have h2p1 : 2 ^ (p - 1) = 1 + k * p * t + p ^ 2 * q := by
    rw [hk, pow_mul, h2d_eq, hq]
  have hsub : 2 ^ (p - 1) - 1 = k * p * t + p ^ 2 * q := by omega
  rw [hsub] at hdvd
  have hkt_dvd : p ^ 2 ∣ k * p * t := by
    obtain ⟨v, hv⟩ := hdvd
    refine ⟨v - q, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨w, hw⟩ := hkt_dvd
  have hkt_eq : k * t = p * w := by
    apply mul_left_cancel₀ hp.ne_zero
    calc p * (k * t) = k * p * t := by ring
      _ = p ^ 2 * w := hw
      _ = p * (p * w) := by ring
  have hp_dvd_kt : p ∣ k * t := ⟨w, hkt_eq⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hk_lt : k < p := by
    have : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
    omega
  have hpk : ¬ (p ∣ k) := by
    intro h
    have := Nat.le_of_dvd hk_pos h
    omega
  have hpt : p ∣ t := (hp.coprime_iff_not_dvd.mpr hpk).dvd_of_dvd_mul_left hp_dvd_kt
  obtain ⟨u, rfl⟩ := hpt
  have hp2_dvd_d : p ^ 2 ∣ 2 ^ d - 1 := ⟨u, by rw [ht]; ring⟩
  rcases hcond with hle | ⟨heven, hlt⟩
  · have h2d_gt1 : 1 < 2 ^ d := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
      omega
    have hpos : 0 < 2 ^ d - 1 := by omega
    have hle' : p ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hp2_dvd_d
    omega
  · set m : ℕ := d / 2
    obtain ⟨r, hr⟩ := heven
    have hm_pos : 0 < m := by omega
    have hm_lt : m < d := by omega
    have h1le_m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    set a : ℕ := 2 ^ m - 1
    have ha : 2 ^ m = a + 1 := by omega
    have hfac : 2 ^ d - 1 = a * (2 ^ m + 1) := by
      have h2d_sq : 2 ^ d = (a + 1) * (a + 1) := by
        rw [show d = m + m by omega, pow_add, ha]
      have ha2 : 2 ^ m + 1 = a + 2 := by omega
      rw [ha2]
      have hcalc : (a + 1) * (a + 1) = a * (a + 2) + 1 := by ring
      omega
    have hpa : ¬ (p ∣ a) := by
      intro hdiv
      have hz : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (2 ^ m - 1) p).mpr hdiv
      rw [Nat.cast_sub h1le_m, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
      have h2m1 : (2 : ZMod p) ^ m = 1 := sub_eq_zero.mp hz
      have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one h2m1
      have : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd_m
      omega
    have hcop2 : Nat.Coprime (p ^ 2) a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left 2
    rw [hfac] at hp2_dvd_d
    have hp2_dvd_plus : p ^ 2 ∣ 2 ^ m + 1 := hcop2.dvd_of_dvd_mul_left hp2_dvd_d
    have hle' : p ^ 2 ≤ 2 ^ m + 1 := Nat.le_of_dvd (by omega) hp2_dvd_plus
    omega
