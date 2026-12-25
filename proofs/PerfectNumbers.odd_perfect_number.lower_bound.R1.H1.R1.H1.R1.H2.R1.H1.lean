import OMAReductions.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1

-- Step PerfectNumbers.odd_perfect_number.lower_bound.R1.H1.R1.H1.R1.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_lower_bound_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hle hodd _ _ _ _ _ hdvd
  have hn0 : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have h11 : 11 ^ 6 ∣ n := dvd_trans ⟨13 ^ 4 * 17 ^ 2 * 19 ^ 4 * 23 ^ 4, by ring⟩ hdvd
  have hbig : 11 ^ 6 ≤ n := Nat.le_of_dvd hn0 h11
  have hlt : 300 < 11 ^ 6 := by norm_num
  omega
