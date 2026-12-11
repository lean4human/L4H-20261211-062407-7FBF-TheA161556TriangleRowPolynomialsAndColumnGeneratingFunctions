import Target

open Polynomial

private theorem rowPolynomial (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), C (triT n j) * X ^ j = aPoly n := by
  classical
  let s := (Finset.range (n + 1)).filter fun j => Even (n - j)
  calc
    _ = ∑ j ∈ s, C (triT n j) * X ^ j := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases h : Even (n - j)
      · simp [h]
      · simp [triT, h]
    _ = aPoly n := by
      unfold aPoly
      refine Finset.sum_bij (fun j _ => (n - j) / 2) ?_ ?_ ?_ ?_
      · intro j hj
        have hjn : j ≤ n := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          omega
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        have hin := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hjn := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hei := Nat.even_iff.mp (Finset.mem_filter.mp hi).2
        have hej := Nat.even_iff.mp (Finset.mem_filter.mp hj).2
        omega
      · intro k hk
        have hkn := Finset.mem_range.mp hk
        refine ⟨n - 2 * k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
        rw [Nat.even_iff]
        omega
      · intro j hj
        have hjn : j ≤ n := by
          have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          omega
        have he : Even (n - j) := (Finset.mem_filter.mp hj).2
        have he' := Nat.even_iff.mp he
        have hindex : 2 * ((n - j) / 2) = n - j := by omega
        simp [triT, hjn, he, hindex, Nat.choose_symm hjn, show n - (n - j) = j by omega]

private theorem columnSeries (j : ℕ) :
    PowerSeries.mk (fun n => triT n j / (Nat.factorial n : ℚ)) =
      PowerSeries.C (1 / (Nat.factorial j : ℚ)) * PowerSeries.X ^ j * Bser := by
  ext n
  rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  by_cases h : j ≤ n
  · rw [ite_eq_left h]
    by_cases he : Even (n - j)
    · simp only [triT, h, he, and_self, ↓reduceIte, Bser, PowerSeries.coeff_mk, Nat.cast_mul]
      have hfactor : (Nat.choose n j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
      have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
      have hnj : ((n - j).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n - j)
      have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
      exact hfactor
    · simp [triT, h, he, Bser]
  · simp [triT, h]

theorem wishpool_solution : wishpool_target_prop :=
  ⟨rowPolynomial, columnSeries⟩
