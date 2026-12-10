-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Entanglement.UniversalTeleportationCriticalConcurrence

open D5.S3.Quantum.Entanglement.UniversalTeleportationCriticalConcurrence
  (psi initial out UsefulUQT NonUnital Cstar conc claim result)
open D5.S3.Quantum.Entanglement.SteeringEllipsoidFullyEntangledFraction (pauli corr)
open D5.S3.QuantumChannels.SwitchUselessConcatenationRefutation (IsKrausChannel)
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)

private theorem teleportationPauli_eq (i : Fin 3) :
    GhosalDasBanerjee2021.pauli i = pauli i := by
  fin_cases i <;> rfl

private theorem teleportationOut_eq {m : ℕ} (a : ℝ)
    (K : Fin m → GhosalDasBanerjee2021.QubitMatrix) :
    GhosalDasBanerjee2021.out a K = out a K := by
  simp only [GhosalDasBanerjee2021.out, out,
    D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap.of_kraus,
    LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    GhosalDasBanerjee2021.initial, initial, rankOneDensity, GhosalDasBanerjee2021.psi, psi]

private theorem teleportationUseful_eq (ρ : GhosalDasBanerjee2021.TwoQubitMatrix) :
    GhosalDasBanerjee2021.UsefulUQT ρ = UsefulUQT ρ := by
  simp only [GhosalDasBanerjee2021.UsefulUQT, UsefulUQT,
    GhosalDasBanerjee2021.corr, corr, teleportationPauli_eq]

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, claim, teleportationOut_eq, teleportationUseful_eq,
    GhosalDasBanerjee2021.IsKrausChannel, IsKrausChannel,
    GhosalDasBanerjee2021.NonUnital, NonUnital, GhosalDasBanerjee2021.Cstar, Cstar,
    GhosalDasBanerjee2021.conc, conc] using result
