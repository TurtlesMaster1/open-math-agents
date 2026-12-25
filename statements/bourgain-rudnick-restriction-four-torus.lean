import Mathlib

/-!
# Bourgain-Rudnick restriction conjecture on the four-torus

Source: https://arxiv.org/abs/1105.0018
(Jean Bourgain and Zeév Rudnick, Restriction of toral eigenfunctions to hypersurfaces and nodal
sets, GAFA 2012; see also Ciprian Demeter, arXiv:2611.29806, 2026)
Credit: @TurtlesMaster1

On the standard flat four-torus `𝕋⁴ = ℝ⁴ / ℤ⁴`, every smooth eigenfunction `u : 𝕋⁴ → ℂ` of the
flat Laplacian satisfying `-Δ u = λ u` (`λ ≥ 0`) has eigenvalue `λ = 4π² N` for some `N : ℕ` (if
`u ≠ 0`) and is a finite trigonometric sum
`u(x) = ∑_{k ∈ ℤ⁴, |k|² = N} c_k exp(2π i ⟨k, x⟩)`, with `∫_{𝕋⁴} |u|² dx = ∑_k |c_k|²`.

By compactness, finite covering, translation invariance, and coordinate-permutation symmetry of
`𝕋⁴`, the uniform `L²`-restriction bound `∫_Σ |u|² dσ ≤ C_Σ ∫_{𝕋⁴} |u|² dx` holds for every
compact smooth embedded hypersurface `Σ ⊂ 𝕋⁴` (possibly with smooth boundary) whose three
principal curvatures are nonzero at every point (as stated in the Left to Solve problem entry;
note that Bourgain-Rudnick Conjecture 1.9 / Demeter Conjecture 1.1 states the upper bound for
compact real-analytic hypersurfaces without a curvature condition) if and only if it holds for
every smooth graph patch `Σ = {(x', φ(x')) : x' ∈ closedBall 0 r}` with `0 < r < 1/2` and
`φ : (Fin 3 → ℝ) → ℝ` smooth (`C^∞`) whose Hessian matrix `D² φ(x')` is invertible
(`det D² φ(x') ≠ 0`, equivalently all three principal curvatures are nonzero) at every point
`x' ∈ closedBall 0 r`. For `r < 1/2` the graph embeds injectively into `ℝ⁴ / ℤ⁴`, with induced
surface measure element `dσ = √(1 + |∇φ(x')|²) dx'`.
-/

namespace OMA.S_bourgain_rudnick_restriction_four_torus

open BigOperators MeasureTheory

/-- Lattice sphere `{k ∈ ℤ⁴ : ∑_i k_i² = N}` indexing the Fourier modes of eigenvalue `4π² N`
on `𝕋⁴ = ℝ⁴ / ℤ⁴`. -/
def latticeSphere (N : ℕ) : Finset (Fin 4 → ℤ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun k => (∑ i : Fin 4, k i ^ 2) = (N : ℤ))

/-- Smooth Laplacian eigenfunction on `𝕋⁴` with eigenvalue `4π² N` and Fourier coefficients `c`. -/
noncomputable def toralEigenfunction (N : ℕ) (c : (Fin 4 → ℤ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ k ∈ latticeSphere N,
    c k * Complex.exp (2 * Complex.I * Real.pi * ∑ i : Fin 4, (k i : ℂ) * (x i : ℂ))

/-- Point `(x' 0, x' 1, x' 2, φ x') ∈ ℝ⁴` on the graph of `φ : (Fin 3 → ℝ) → ℝ`. -/
def graphPoint (φ : (Fin 3 → ℝ) → ℝ) (x' : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x' 0, x' 1, x' 2, φ x']

/-- The `3 × 3` Hessian matrix `D² φ(x')` of second partial derivatives of `φ` at `x'`. -/
noncomputable def hessian (φ : (Fin 3 → ℝ) → ℝ) (x' : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    fderiv ℝ (fun y : Fin 3 → ℝ => fderiv ℝ φ y (Pi.single j (1 : ℝ))) x' (Pi.single i (1 : ℝ))

/-- Induced hypersurface area density `√(1 + |∇φ(x')|²)` on the graph of `φ`. -/
noncomputable def surfaceDensity (φ : (Fin 3 → ℝ) → ℝ) (x' : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ i : Fin 3, (fderiv ℝ φ x' (Pi.single i (1 : ℝ))) ^ 2)

/-- Bourgain-Rudnick uniform `L²`-restriction conjecture on `𝕋⁴`: for every compact smooth
embedded hypersurface patch with everywhere nonzero principal curvatures (equivalently, every
smooth graph patch over `closedBall 0 r`, `0 < r < 1/2`, with everywhere invertible Hessian),
there is a constant `C` independent of the eigenvalue `4π² N` and eigenfunction `u` such that
`∫_Σ |u|² dσ ≤ C ∫_{𝕋⁴} |u|² dx`. -/
theorem main :
    ∀ (φ : (Fin 3 → ℝ) → ℝ) (r : ℝ),
      0 < r → r < 1 / 2 →
      ContDiff ℝ (⊤ : ℕ∞) φ →
      (∀ x' ∈ Metric.closedBall (0 : Fin 3 → ℝ) r, (hessian φ x').det ≠ 0) →
      ∃ C : ℝ, ∀ (N : ℕ) (c : (Fin 4 → ℤ) → ℂ),
        (∫ x' in Metric.closedBall (0 : Fin 3 → ℝ) r,
          ‖toralEigenfunction N c (graphPoint φ x')‖ ^ 2 * surfaceDensity φ x') ≤
          C * ∑ k ∈ latticeSphere N, ‖c k‖ ^ 2 := by
  sorry

end OMA.S_bourgain_rudnick_restriction_four_torus
