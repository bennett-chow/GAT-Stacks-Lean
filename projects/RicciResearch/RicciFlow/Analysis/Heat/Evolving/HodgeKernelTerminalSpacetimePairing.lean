/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HodgeEvolutionRowSobolevRegularity
import RicciFlow.Analysis.Heat.Evolving.HodgeKernel
import RicciFlow.Geometry.Metric.CovectorSharp

/-! Joint smoothness of actual kernel pairings in terminal time and both
spatial endpoints, with the initial time fixed. -/

noncomputable section
open Set Filter MeasureTheory Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Sobolev
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s b : ℝ} (hsb : s < b)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s b))
  (hflow : ∀ r ∈ Icc s b, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s b) r)

/-- All mixed derivatives in terminal time and both spatial endpoints
exist for the actual row paired with smooth endpoint vector fields. -/
theorem oneFormHeatEvolutionSmoothRow_joint_contMDiffOn_Ioc
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => oneFormHeatEvolutionSmoothRow g hg hflow X z.1
        z.2 (fun _ => Y z.2)) ((Ioc s b ×ˢ univ) ×ˢ univ) := by
  by_cases hdim : Module.finrank ℝ E = 0
  · have hz (z : (ℝ × M) × M) : oneFormHeatEvolutionSmoothRow g hg hflow X z.1
        z.2 (fun _ => Y z.2) = 0 := by
      rw [RicciFlow.Geometry.Manifold.covector_eq_zero_of_finrank_eq_zero hdim
        (oneFormHeatEvolutionSmoothRow g hg hflow X z.1 z.2)]
      rfl
    simpa only [hz] using (contMDiffOn_const (I := (𝓘(ℝ, ℝ).prod I).prod I) (c := (0 : ℝ)))
  let : NeZero (Module.finrank ℝ E) := ⟨hdim⟩
  rw [contMDiffOn_infty]
  intro n
  let k := Module.finrank ℝ E / 2 + 1 + n
  have hsnd : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) I n
      (Prod.snd : (ℝ × M) × M → M) ((Ioc s b ×ˢ univ) ×ˢ univ) :=
    contMDiffOn_snd
  have hfst : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) (𝓘(ℝ, ℝ).prod I) n
      (Prod.fst : (ℝ × M) × M → ℝ × M) ((Ioc s b ×ˢ univ) ×ˢ univ) :=
    contMDiffOn_fst
  have he := (covectorHsEvaluation_contMDiff (g s) n Y).comp_contMDiffOn
    hsnd
  have hr := ((oneFormHeatEvolutionSmoothRow_contMDiffOn_sobolev_Ioc g hg hflow k X).of_le
    (show (n : ℕ∞ω) ≤ ∞ by simp)).comp
      hfst (fun _ hz => hz.1)
  apply (he.clm_apply hr).congr
  intro z _
  dsimp only [Function.comp_apply]
  rw [covectorHsEvaluation_ccTensorToHs, compactCovariantTensor_apply_unit]
  rfl

/-- Interior restriction of the terminal-endpoint regularity theorem. -/
theorem oneFormHeatEvolutionSmoothRow_joint_contMDiffOn
    (X Y : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M => oneFormHeatEvolutionSmoothRow g hg hflow X z.1
        z.2 (fun _ => Y z.2)) ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  exact (oneFormHeatEvolutionSmoothRow_joint_contMDiffOn_Ioc g hg hflow X Y).mono
    (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Subset.rfl)

/-- The previously constructed actual geometric kernel on each subslab.
The time-variable family is zero outside s<r<=b, where no heat assertion is made. -/
def oneFormHeatEvolutionKernel (r : ℝ) (x y : M) :
    Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 1 I x :=
  if hr : r ∈ Ioc s b then
    oneFormHeatKernel g hr.1
      (hg.mono (prod_mono Subset.rfl (Icc_subset_Icc le_rfl hr.2)))
      (fun a ha x v w => (hflow a ⟨ha.1, ha.2.trans hr.2⟩ x v w).mono
        (Icc_subset_Icc le_rfl hr.2)) x y
  else 0

/-- Every geometric kernel pairing is jointly smooth in terminal time
and both spatial endpoints. The source metric is not used to replace the
initial metric in the row pairing. -/
theorem oneFormHeatEvolutionKernel_joint_pairing_contMDiffOn_Ioc
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M =>
        oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2 (η z.2)
          (fun _ => X z.1.2)) ((Ioc s b ×ˢ univ) ×ˢ univ) := by
  apply (oneFormHeatEvolutionSmoothRow_joint_contMDiffOn_Ioc g hg hflow X
    (RicciFlow.Geometry.Metric.covectorSharp (g s) η)).congr
  intro z hz
  have hr : z.1.1 ∈ Ioc s b := ⟨hz.1.1.1, hz.1.1.2⟩
  rw [oneFormHeatEvolutionKernel, dite_eq_left hr, oneFormHeatKernel_apply,
    inner0S_one_eq_eval_sharp_right,
    cotangentToDual_apply,
    oneFormHeatEvolutionSmoothRow, dite_eq_left hr]
  rfl

/-- Interior restriction of the terminal-endpoint regularity theorem. -/
theorem oneFormHeatEvolutionKernel_joint_pairing_contMDiffOn
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × M) × M =>
        oneFormHeatEvolutionKernel g hg hflow z.1.1 z.1.2 z.2 (η z.2)
          (fun _ => X z.1.2)) ((Ioo s b ×ˢ univ) ×ˢ univ) := by
  exact (oneFormHeatEvolutionKernel_joint_pairing_contMDiffOn_Ioc g hg hflow X η).mono
    (prod_mono (prod_mono Ioo_subset_Ioc_self Subset.rfl) Subset.rfl)

end RicciFlow.Analysis.Heat.Evolving
