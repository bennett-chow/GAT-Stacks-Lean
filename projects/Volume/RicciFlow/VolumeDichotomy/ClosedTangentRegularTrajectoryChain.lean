/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRegularTrajectoryAction
import RicciFlow.Bamler.Entropy.KernelPotentialRegularity
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The actual kernel action inequality along a regular backward curve

The curve derivative is derived by the manifold chain rule from the actual joint
kernel regularity. This is the differential step toward Bamler III, arXiv v2,
Lemma `Lem_LL_in_XX`, equation `eq_K_lower_lem`; the pole boundary and integration
are separate steps. The source manifold is closed, not the noncompact limit locus.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] in
private theorem scalar_comp_curve_hasDerivAt
    (f : M → ℝ) {γ : ℝ → M} {r : ℝ} (v : TangentSpace I (γ r))
    (hf : MDifferentiableAt I 𝓘(ℝ) f (γ r))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (f ∘ γ) (mvfderiv I f (γ r) v) r := by
  have hc := (hf.hasMFDerivAt.comp r hγ).hasFDerivAt
  let a := mvfderiv I f (γ r) v
  have he : (mfderiv I 𝓘(ℝ) f (γ r)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v) =
      (ContinuousLinearMap.toSpanSingleton ℝ a : ℝ →L[ℝ] ℝ) := by
    apply ContinuousLinearMap.ext
    intro z
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      one_apply_eq_self]
    change NormedSpace.fromTangentSpace (f (γ r))
      ((mfderiv I 𝓘(ℝ) f (γ r)) (z • v)) = z • a
    rw [map_smul]
    rfl
  exact hasDerivAt_iff_hasFDerivAt.mpr (hc.congr_fderiv he)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem scalar_family_backward_curve_hasDerivAt
    (g : SmoothRiemannianMetric I M) (f : ℝ → M → ℝ) (T r a : ℝ) (γ : ℝ → M)
    (v : TangentSpace I (γ r))
    (hf : MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ)
      (fun z : ℝ × M => f z.1 z.2) (T - r, γ r))
    (ht : HasDerivAt (fun s => f s (γ r)) a (T - r))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivAt (fun s => f (T - s) (γ s))
      (-a + g.inner (γ r) (gradientFun g (f (T - r)) (γ r)) v) r := by
  have hclock := ((hasDerivAt_id r).const_sub T).hasFDerivAt.hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ) (𝓘(ℝ).prod I)
      (fun s => (T - s, γ s)) r
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        ((-1, v) : TangentSpace (𝓘(ℝ).prod I) (T - r, γ r))) := by
    apply (hclock.prodMk hγ).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro z
    rfl
  have hd := scalar_comp_curve_hasDerivAt
    (fun z : ℝ × M => f z.1 z.2) ((-1, v) :
      TangentSpace (𝓘(ℝ).prod I) (T - r, γ r)) hf hp
  have he : mvfderiv (𝓘(ℝ).prod I) (fun z : ℝ × M => f z.1 z.2)
      (T - r, γ r) (-1, v) =
        -a + g.inner (γ r) (gradientFun g (f (T - r)) (γ r)) v := by
    change NormedSpace.fromTangentSpace (f (T - r) (γ r))
      (mfderiv (𝓘(ℝ).prod I) 𝓘(ℝ) (fun z : ℝ × M => f z.1 z.2)
        (T - r, γ r) (-1, v)) = _
    have hsplit := mfderiv_prod_eq_add_apply (v := ((-1, v) :
      TangentSpace (𝓘(ℝ).prod I) (T - r, γ r))) hf
    have hsplitReal := congrArg (NormedSpace.fromTangentSpace (f (T - r) (γ r))) hsplit
    calc
      _ = _ := hsplitReal
      _ = _ := by
        rw [map_add]
        change mvfderiv 𝓘(ℝ) (fun s => f s (γ r)) (T - r) (-1) +
          mvfderiv I (f (T - r)) (γ r) v = _
        rw [mvfderiv_eq_fderiv, ht.hasFDerivAt.fderiv,
          ← inner_gradientFun g (f (T - r)) (γ r) v]
        change (-1 : ℝ) * a + _ = _
        ring
  exact hd.congr_deriv he

/-- Every C¹ backward curve satisfies the genuine kernel action differential
inequality. Its derivative is produced, rather than supplied as an extra PDE input. -/
theorem kernelPotential_backward_curve_action_inequality
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hr : T - r ∈ Ioo a T) (hTb : T ≤ b) (p : M) (γ : ℝ → M)
    (v : TangentSpace I (γ r))
    (hγ : HasMFDerivAt 𝓘(ℝ) I γ r ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    2 * r * deriv (fun s => kernelPotential S.base.metric K (T - s) T p (γ s)) r +
        kernelPotential S.base.metric K (T - r) T p (γ r) ≤
      r * (metricScalarAt (S.base.metric (T - r)) (γ r) +
        (S.base.metric (T - r)).inner (γ r) v v) := by
  have smooth : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun z : ℝ × M => kernelPotential S.base.metric K z.1 T p z.2)
      (Ioo a T ×ˢ (univ : Set M)) :=
    (kernelPotential_contMDiffOn_earlier hK hTb p).mono
      (fun _ hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩)
  have atPoint := (smooth (T - r, γ r) ⟨hr, mem_univ _⟩).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr, mem_univ _⟩)
  have htime := kernelPotential_earlier_hasDerivAt S hS hflow hg hK hr hTb p (γ r)
  have chain := scalar_family_backward_curve_hasDerivAt (S.base.metric (T - r))
    (fun t x => kernelPotential S.base.metric K t T p x) T r _ γ v
    (atPoint.mdifferentiableAt (by norm_num)) htime hγ
  have point := kernelPotential_backward_directional_action_inequality S hS hflow hg hK
    hr hTb p (γ r) v
  dsimp only at point
  rw [htime.deriv] at point
  rw [chain.deriv]
  simpa only [sub_sub_cancel] using point

end RicciFlow.VolumeDichotomy
