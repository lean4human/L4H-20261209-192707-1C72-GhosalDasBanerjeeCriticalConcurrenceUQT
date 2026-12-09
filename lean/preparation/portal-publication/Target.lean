import Mathlib

open Matrix
open scoped BigOperators Kronecker

abbrev GhosalDasBanerjee2021.QubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev GhosalDasBanerjee2021.TwoQubitMatrix :=
  Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- The Schmidt-form input vector, with Alice as the first tensor factor. -/
noncomputable def GhosalDasBanerjee2021.psi (a : ℝ) (p : Fin 2 × Fin 2) : ℂ :=
  if p = (0, 0) then (Real.sqrt a : ℂ)
  else if p = (1, 1) then (Real.sqrt (1 - a) : ℂ)
  else 0

noncomputable def GhosalDasBanerjee2021.initial (a : ℝ) : GhosalDasBanerjee2021.TwoQubitMatrix :=
  Matrix.vecMulVec (GhosalDasBanerjee2021.psi a) (star (GhosalDasBanerjee2021.psi a))

def GhosalDasBanerjee2021.IsKrausChannel {m : ℕ}
    (K : Fin m → GhosalDasBanerjee2021.QubitMatrix) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

def GhosalDasBanerjee2021.NonUnital {m : ℕ}
    (K : Fin m → GhosalDasBanerjee2021.QubitMatrix) : Prop :=
  ∑ k, K k * (K k)ᴴ ≠ 1

/-- The shared output after the channel acts on Bob's qubit. -/
noncomputable def GhosalDasBanerjee2021.out {m : ℕ} (a : ℝ)
    (K : Fin m → GhosalDasBanerjee2021.QubitMatrix) : GhosalDasBanerjee2021.TwoQubitMatrix :=
  let L : Fin m → GhosalDasBanerjee2021.TwoQubitMatrix :=
    fun k => (1 : GhosalDasBanerjee2021.QubitMatrix) ⊗ₖ K k
  ∑ k, L k * GhosalDasBanerjee2021.initial a * (L k)ᴴ

/-- The Pauli matrices in the order X, Y, Z. -/
noncomputable def GhosalDasBanerjee2021.pauli (i : Fin 3) : GhosalDasBanerjee2021.QubitMatrix :=
  let X : GhosalDasBanerjee2021.QubitMatrix := !![0, 1; 1, 0]
  let Z : GhosalDasBanerjee2021.QubitMatrix := !![1, 0; 0, -1]
  ![X, Complex.I • (X * Z), Z] i

noncomputable def GhosalDasBanerjee2021.corr (ρ : GhosalDasBanerjee2021.TwoQubitMatrix)
    (i j : Fin 3) : ℝ :=
  (Matrix.trace (ρ * (GhosalDasBanerjee2021.pauli i ⊗ₖ GhosalDasBanerjee2021.pauli j))).re

/-- The paper's usefulness and universality criterion in a local unitary frame. -/
def GhosalDasBanerjee2021.UsefulUQT (ρ : GhosalDasBanerjee2021.TwoQubitMatrix) : Prop :=
  ∃ (U V : GhosalDasBanerjee2021.QubitMatrix) (t : ℝ),
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ (1 / 3 : ℝ) < t ∧
      GhosalDasBanerjee2021.corr ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) =
        fun i j => if i = j then -t else 0

noncomputable def GhosalDasBanerjee2021.Cstar : ℝ := Real.sqrt (5 - 2 * Real.sqrt 3) / 3

noncomputable def GhosalDasBanerjee2021.conc (a : ℝ) : ℝ := 2 * Real.sqrt (a * (1 - a))

/-- The exact threshold, with necessity for all channels and non-unital attainment above it. -/
def wishpool_target_prop : Prop :=
  ∀ a : ℝ, (1 / 2 : ℝ) < a → a < 1 →
    (∀ (m : ℕ) (K : Fin m → GhosalDasBanerjee2021.QubitMatrix),
      GhosalDasBanerjee2021.IsKrausChannel K →
      GhosalDasBanerjee2021.UsefulUQT (GhosalDasBanerjee2021.out a K) →
      GhosalDasBanerjee2021.Cstar < GhosalDasBanerjee2021.conc a) ∧
    (GhosalDasBanerjee2021.Cstar < GhosalDasBanerjee2021.conc a →
      ∃ (m : ℕ) (K : Fin m → GhosalDasBanerjee2021.QubitMatrix),
        GhosalDasBanerjee2021.IsKrausChannel K ∧ GhosalDasBanerjee2021.NonUnital K ∧
          GhosalDasBanerjee2021.UsefulUQT (GhosalDasBanerjee2021.out a K))
