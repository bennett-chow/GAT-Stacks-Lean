import Smoothability.Topology.TangentSpinorHermitianRegularity

/-! Regularity of the original Hermitian pairing along arbitrary varying base maps. -/

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.TangentSpinLift

open PositiveCliffordQuaternionic
local notation "S" => Fin 4 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

private local instance hermitianFamilyBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {n : ℕ∞ω}

private theorem contDiff_pairing :
    ContDiff ℝ n (fun p : S × S => spinorHermitian p.1 p.2) := by
  change ContDiff ℝ n (fun p : S × S => ∑ i : Fin 4, star (p.1 i) * p.2 i)
  apply ContDiff.sum
  intro i _
  have hi := contDiff_apply (n := n) ℝ (fun _ : Fin 4 => ℂ) i
  exact (Complex.conjCLE.contDiff.comp (hi.comp contDiff_fst)).mul (hi.comp contDiff_snd)

/-- The original Hermitian pairing preserves regularity for two bundle-valued maps
over the same varying base map. No regularity of stored fibre coordinates is assumed. -/
theorem contMDiffAt_spinorHermitianFiber_totalSpace
    {b : P → M} {ψ φ : ∀ p, s.spinorCore.Fiber (b p)} {p : P}
    (hψ : ContMDiffAt IP (I.prod 𝓘(ℝ, S)) n
      (fun q => TotalSpace.mk' S (b q) (ψ q)) p)
    (hφ : ContMDiffAt IP (I.prod 𝓘(ℝ, S)) n
      (fun q => TotalSpace.mk' S (b q) (φ q)) p) :
    ContMDiffAt IP 𝓘(ℝ, ℂ) n (fun q => s.spinorHermitianFiber (b q) (ψ q) (φ q)) p := by
  have hp := Bundle.contMDiffAt_totalSpace.mp hψ
  have hq := Bundle.contMDiffAt_totalSpace.mp hφ
  have hh := contDiff_pairing.comp_contMDiffAt (hp.2.prodMk_space hq.2)
  apply hh.congr_of_eventuallyEq
  have hnear : ∀ᶠ q in 𝓝 p, b q ∈ s.smoothFrameLiftCover.cover (b p) :=
    hp.1.continuousAt ((s.smoothFrameLiftCover.cover (b p)).isOpen.mem_nhds
      (s.smoothFrameLiftCover.mem_cover (b p)))
  filter_upwards [hnear] with q hmem
  exact (s.spinorHermitianFiber_connectionChart (b p) (b q) hmem (ψ q) (φ q)).symm

end Smoothability.TangentSpinLift
