/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.ConjugateStationaryPoissonLift

/-! # Local Poisson construction for the actual smooth positive coefficient -/

noncomputable section
open Set Filter MeasureTheory DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open scoped ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy.Closing
variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- The uniformly elliptic auxiliary coefficient is constructed from the
actual smooth positive matrix on a neighborhood of the compact domain. -/
theorem exists_local_smooth_poisson_lift
    {O Ω U : Set V} (hd : 2 ≤ d) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsCompact (closure Ω))
    (hΩO : closure Ω ⊆ O) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    {f : V → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ Ω) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧
      HasWeakDiv (fun x => -f x)
        (fun x => matMulE (a x) (smoothGradField v x)) U := by
  obtain ⟨B, hBa, hBpos, _⟩ :=
    exists_smoothEllipticBilinearForm_extension hO hΩc hΩO a ha hpos
  obtain ⟨A, hA⟩ := ellipticCoeff_of_continuous_posDef_on_compact
    hΩ.measurableSet (subset_closure : Ω ⊆ closure Ω) hΩc B.a
    (fun i j => (B.smooth_a i j).continuous.measurable)
    (fun i j => (B.smooth_a i j).continuous.continuousOn)
    (fun x _ => hBpos x)
  obtain ⟨v, hv, hdiv⟩ := exists_smooth_poisson_lift_of_compact_source
    hd hΩ hΩb hU hUc hUΩ A B (by intro x _; rw [hA]) hf hfc hfs
  refine ⟨v, hv, hdiv.congr_ae EventuallyEq.rfl ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [hA, hBa x (subset_closure (hUΩ (subset_closure hx))) ]

/-- Local smooth forcing needs no global extension premise: a compact
cutoff constructs the source extension and is identically one on the whole
interior domain where the lift is used. -/
theorem exists_local_smooth_poisson_lift_of_local_source
    {O Ω U : Set V} (hd : 2 ≤ d) (hO : IsOpen O) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩc : IsCompact (closure Ω))
    (hΩO : closure Ω ⊆ O) (hU : IsOpen U)
    (hUc : IsCompact (closure U)) (hUΩ : closure U ⊆ Ω)
    (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) O)
    (hpos : ∀ x ∈ O, (a x).PosDef)
    {F : V → ℝ} (hF : ContDiffOn ℝ ∞ F O) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v U ∧
      HasWeakDiv (fun x => -F x)
        (fun x => matMulE (a x) (smoothGradField v x)) U := by
  obtain ⟨χ, hχ, hχc, hχone, hχs, _⟩ := exists_bump_compact hUc hΩ hUΩ
  let f : V → ℝ := fun x => χ x * F x
  have hf : ContDiff ℝ ∞ f := by
    simpa only [smul_eq_mul] using contDiff_cutoff_smul hΩ hχ hχs
      (hF.mono (subset_closure.trans hΩO))
  have hfc : HasCompactSupport f := hχc.mul_right
  have hfs : tsupport f ⊆ Ω := tsupport_mul_subset_left.trans hχs
  obtain ⟨v, hv, hdiv⟩ := exists_local_smooth_poisson_lift hd hO hΩ hΩb
    hΩc hΩO hU hUc hUΩ a ha hpos hf hfc hfs
  refine ⟨v, hv, hdiv.congr_ae ?_ EventuallyEq.rfl⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  have hχx := hχone.self_of_nhdsSet (subset_closure hx)
  simp only [f, hχx, Pi.one_apply, one_mul]

end RicciFlow.VolumeDichotomy.Closing
