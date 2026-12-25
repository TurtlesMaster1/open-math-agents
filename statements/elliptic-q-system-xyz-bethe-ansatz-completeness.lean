import Mathlib

/-!
# Completeness of the Elliptic Q-system for XYZ Spin Chains

Source: https://arxiv.org/abs/2612.10846
(Yunfeng Jiang, Yi-Chao Liu, Yuan Miao and Zi-Xi Tan, December 2026, eqs. (3)-(6), (11)-(12),
and (16)-(18))
Credit: @TurtlesMaster1

Let `L = 2M ≥ 2` be even (`M = m + 1`), `τ ∈ ℂ` with `Im τ > 0`, and `η ∈ ℂ` generic
(`k * η ∉ ℤ + τ ℤ` for every integer `k ≥ 1`). The Jacobi theta functions `θ₁, θ₂, θ₃, θ₄` are
normalized so that `θ₁(u | τ)` has simple zeros at `ℤ + τ ℤ` with
`θ₁(u + 1 | τ) = -θ₁(u | τ)` and `θ₁(u + τ | τ) = -exp(-π i (2 u + τ)) θ₁(u | τ)`, and `θ₅ := θ₁`.

The homogeneous periodic spin-1/2 XYZ transfer matrix on `(ℂ²)^{⊗ L}` is
`T(u) = tr_a (R_{a 1}(u) ⋯ R_{a L}(u))` with
`R_{ab}(u) = ∑_{α=0}^3 W_α(u) σ^α_a ⊗ σ^α_b` and
`W_α(u) = θ₁(η | τ) θ_{5 - α}(u + η/2 | τ) / (2 θ_{5 - α}(η/2 | τ))`.
A function `T : ℂ → ℂ` is a physical eigenvalue of `T` if there is a nonzero vector `v`
(independent of `u`) such that `T(u) v = T(u) • v` for all `u ∈ ℂ`.

For `ν₁, ν₃ ∈ {0, 1}` and Bethe roots `u_1, ..., u_M ∈ ℂ` satisfying the sum rule
`∑_j u_j ≡ -M η / 2 + (M + ν₁) / 2 - (M + ν₃) τ / 2 (mod ℤ)`, put
`Q_{0, 0}(u) = θ₁(u + η/2 | τ)^L`,
`Q_{1, 0}(u) = exp(π i (M + ν₃) u) ∏_{j=1}^M θ₁(u - u_j | τ)`,
`Q_{1, n}(u) = Q_{1, n-1}(u + η/2) - Q_{1, n-1}(u - η/2)` (`n = 1, 2`),
and require entire functions `Q_{0, 1}, Q_{0, 2} : ℂ → ℂ` solving the `QQ`-relations
`Q_{1, 0} Q_{0, 1} = Q_{1, 1}^+ Q_{0, 0}^- - Q_{1, 1}^- Q_{0, 0}^+` and
`Q_{1, 1} Q_{0, 2} = Q_{1, 2}^+ Q_{0, 1}^- - Q_{1, 2}^- Q_{0, 1}^+`.
The associated transfer-matrix function is `T(u) = Q_{0, 1}(u) + θ₁(u + η | τ)^L + θ₁(u | τ)^L`.

Conjecture: for every even `L = 2(m + 1)` and generic `(η, τ)` with `Im τ > 0`, a function
`T : ℂ → ℂ` arises from a solution of the elliptic `Q`-system (for some `ν₁, ν₃ ∈ {0, 1}`)
if and only if `T` is a physical eigenvalue of the XYZ transfer matrix.
-/

namespace OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness

open BigOperators

/-- Jacobi theta function `θ₁(u | τ)` with simple zeros at `ℤ + τ ℤ`,
`θ₁(u + 1 | τ) = -θ₁(u | τ)`, and `θ₁(u + τ | τ) = -exp(-π i (2 u + τ)) θ₁(u | τ)`. -/
noncomputable def theta1 (u τ : ℂ) : ℂ :=
  -(∑' n : ℤ,
    Complex.exp (Complex.I * Real.pi * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * (u + 1 / 2)))

/-- Jacobi theta function `θ₂(u | τ)`. -/
noncomputable def theta2 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (Complex.I * Real.pi * ((n : ℂ) + 1 / 2) ^ 2 * τ +
      2 * Complex.I * Real.pi * ((n : ℂ) + 1 / 2) * u)

/-- Jacobi theta function `θ₃(u | τ)`. -/
noncomputable def theta3 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ,
    Complex.exp (Complex.I * Real.pi * (n : ℂ) ^ 2 * τ +
      2 * Complex.I * Real.pi * (n : ℂ) * u)

/-- Jacobi theta function `θ₄(u | τ)`. -/
noncomputable def theta4 (u τ : ℂ) : ℂ :=
  ∑' n : ℤ,
    ((-1 : ℂ) ^ n) *
      Complex.exp (Complex.I * Real.pi * (n : ℂ) ^ 2 * τ +
        2 * Complex.I * Real.pi * (n : ℂ) * u)

/-- Indexing `θ_{5 - α}` for `α ∈ {0, 1, 2, 3}` with `θ₅ := θ₁`. -/
noncomputable def thetaWeight (α : Fin 4) (u τ : ℂ) : ℂ :=
  match α.val with
  | 0 => theta1 u τ
  | 1 => theta4 u τ
  | 2 => theta3 u τ
  | _ => theta2 u τ

/-- Pauli matrices `σ⁰ = I, σ¹, σ², σ³` on `ℂ²`. -/
def pauli (α : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match α.val with
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => ![![0, 1], ![1, 0]]
  | 2 => ![![0, -Complex.I], ![Complex.I, 0]]
  | _ => ![![1, 0], ![0, -1]]

/-- Boltzmann weights `W_α(u) = θ₁(η | τ) θ_{5 - α}(u + η/2 | τ) / (2 θ_{5 - α}(η/2 | τ))`. -/
noncomputable def weightW (α : Fin 4) (η τ u : ℂ) : ℂ :=
  theta1 η τ * thetaWeight α (u + η / 2) τ / (2 * thetaWeight α (η / 2) τ)

/-- The elliptic `R`-matrix `R_{ab}(u) = ∑_{α=0}^3 W_α(u) σ^α_a ⊗ σ^α_b`. -/
noncomputable def rMatrix (η τ u : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => ∑ α : Fin 4, weightW α η τ u * pauli α p.1 q.1 * pauli α p.2 q.2

/-- Transfer matrix `T(u) = tr_a (R_{a 1}(u) ⋯ R_{a L}(u))` for even length `L = 2 * (m + 1)`. -/
noncomputable def transferMatrix (m : ℕ) (η τ u : ℂ) :
    Matrix (Fin (2 * m + 2) → Fin 2) (Fin (2 * m + 2) → Fin 2) ℂ :=
  fun s s' =>
    ∑ a : Fin (2 * m + 2) → Fin 2,
      ∏ j : Fin (2 * m + 2), rMatrix η τ u (a j, s j) (a (j + 1), s' j)

/-- Genericity condition on `η`: `k * η ∉ ℤ + τ ℤ` for every integer `k ≥ 1`. -/
def IsGenericEta (η τ : ℂ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p q : ℤ, (k : ℂ) * η ≠ (p : ℂ) + (q : ℂ) * τ

/-- `T : ℂ → ℂ` is a physical eigenvalue of the periodic XYZ transfer matrix `T(u)`. -/
def IsPhysicalEigenvalue (m : ℕ) (η τ : ℂ) (T : ℂ → ℂ) : Prop :=
  ∃ v : (Fin (2 * m + 2) → Fin 2) → ℂ, v ≠ 0 ∧
    ∀ u : ℂ, Matrix.mulVec (transferMatrix m η τ u) v = fun s => T u * v s

/-- `Q_{0, 0}(u) = θ₁(u + η/2 | τ)^L` for `L = 2 * (m + 1)`. -/
noncomputable def q00 (m : ℕ) (η τ u : ℂ) : ℂ :=
  theta1 (u + η / 2) τ ^ (2 * m + 2)

/-- `Q_{1, 0}(u) = exp(π i (M + ν₃) u) ∏_{j=1}^M θ₁(u - u_j | τ)` for `M = m + 1`. -/
noncomputable def q10 (m : ℕ) (ν₃ : Fin 2) (roots : Fin (m + 1) → ℂ) (τ u : ℂ) : ℂ :=
  Complex.exp (Complex.I * Real.pi * ((m + 1 : ℂ) + (ν₃.val : ℂ)) * u) *
    ∏ j : Fin (m + 1), theta1 (u - roots j) τ

/-- `Q_{1, 1}(u) = Q_{1, 0}(u + η/2) - Q_{1, 0}(u - η/2)`. -/
noncomputable def q11 (m : ℕ) (ν₃ : Fin 2) (roots : Fin (m + 1) → ℂ) (η τ u : ℂ) : ℂ :=
  q10 m ν₃ roots τ (u + η / 2) - q10 m ν₃ roots τ (u - η / 2)

/-- `Q_{1, 2}(u) = Q_{1, 1}(u + η/2) - Q_{1, 1}(u - η/2)`. -/
noncomputable def q12 (m : ℕ) (ν₃ : Fin 2) (roots : Fin (m + 1) → ℂ) (η τ u : ℂ) : ℂ :=
  q11 m ν₃ roots η τ (u + η / 2) - q11 m ν₃ roots η τ (u - η / 2)

/-- `T : ℂ → ℂ` arises from a solution of the elliptic `Q`-system (in some sector `(ν₁, ν₃)`):
Bethe roots satisfying the sum rule mod `ℤ` and entire functions `Q_{0, 1}, Q_{0, 2}` satisfying
the `QQ`-relations, with `T(u) = Q_{0, 1}(u) + θ₁(u + η | τ)^L + θ₁(u | τ)^L`. -/
def IsQSystemT (m : ℕ) (η τ : ℂ) (T : ℂ → ℂ) : Prop :=
  ∃ (ν₁ ν₃ : Fin 2) (roots : Fin (m + 1) → ℂ) (Q01 Q02 : ℂ → ℂ),
    (∃ k : ℤ,
      (∑ j : Fin (m + 1), roots j) =
        -((m + 1 : ℂ) * η / 2) + ((m + 1 : ℂ) + (ν₁.val : ℂ)) / 2 -
          ((m + 1 : ℂ) + (ν₃.val : ℂ)) / 2 * τ + (k : ℂ)) ∧
    Differentiable ℂ Q01 ∧
    Differentiable ℂ Q02 ∧
    (∀ u : ℂ,
      q10 m ν₃ roots τ u * Q01 u =
        q11 m ν₃ roots η τ (u + η / 2) * q00 m η τ (u - η / 2) -
          q11 m ν₃ roots η τ (u - η / 2) * q00 m η τ (u + η / 2)) ∧
    (∀ u : ℂ,
      q11 m ν₃ roots η τ u * Q02 u =
        q12 m ν₃ roots η τ (u + η / 2) * Q01 (u - η / 2) -
          q12 m ν₃ roots η τ (u - η / 2) * Q01 (u + η / 2)) ∧
    (∀ u : ℂ,
      T u = Q01 u + theta1 (u + η) τ ^ (2 * m + 2) + theta1 u τ ^ (2 * m + 2))

/-- Completeness conjecture (Jiang, Liu, Miao and Tan, arXiv:2612.10846): for every even length
`L = 2(m + 1)` and generic `(η, τ)` with `Im τ > 0`, the elliptic `Q`-system produces all and
only the physical eigenvalues of the periodic spin-1/2 XYZ transfer matrix. -/
theorem main :
    ∀ (m : ℕ) (η τ : ℂ), 0 < τ.im → IsGenericEta η τ →
      ∀ T : ℂ → ℂ, IsQSystemT m η τ T ↔ IsPhysicalEigenvalue m η τ T := by
  sorry

end OMA.S_elliptic_q_system_xyz_bethe_ansatz_completeness
