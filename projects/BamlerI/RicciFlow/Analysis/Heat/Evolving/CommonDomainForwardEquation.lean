/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.ClosedForwardEuclideanCoefficients
import RicciFlow.Geometry.Operator.IntrinsicFromClosedParabolicChart
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.ClosedEquationExtension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalPullback

/-! # Actual forward heat evolution on a common geometric domain

A full-source partial diffeomorphism pulls the original compact-data kernel
integral through unchanged time and sample volume. The actual tensor pullback
metric produces the homogeneous chart and intrinsic heat equations on a closed
working cylinder, including its terminal face. The original analytic interval
is kept separate from the later geometric interval. No completeness of the
common domain or convergence to a limit is required.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators

namespace RicciFlow.Analysis.Heat.Evolving

universe uM uP uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H P]
  [IsManifold I ∞ P] [T2Space P]

omit [IsManifold I ∞ P] [T2Space P] in
/-- The original compact-data kernel integral is jointly smooth on a closed
positive-gap cylinder after the same full-source spatial pullback. -/
theorem compactDataEvolution_common_domain_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a₀ b₀ : ℝ}
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a₀ b₀ K)
    (Psi : PartialDiffeomorph I I P M ∞) (hsource : Psi.source = univ)
    (f : M → ℝ) (hf : Continuous f)
    {s c d : ℝ} (hs : a₀ ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ b₀) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × P => compactDataEvolution g K s f z.1 (Psi z.2))
      (Icc c d ×ˢ univ) := by
  have hPsi : ContMDiff I I ∞ (Psi : P → M) :=
    contMDiffOn_univ.mp (by simpa only [hsource] using Psi.contMDiffOn_toFun)
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun z : ℝ × P => (z.1, Psi z.2)) :=
    contMDiff_fst.prodMk (hPsi.comp contMDiff_snd)
  have hh := hK.smoothPositiveTimeData s ⟨hs, hsc.trans (hcd.trans_le hd)⟩ f hf
  apply (hh.comp hmap.contMDiffOn ?_).congr
  · intro z _
    rfl
  · intro z hz
    exact ⟨⟨hsc.trans_le hz.1.1, hz.1.2.trans hd⟩, mem_univ _⟩

omit [T2Space P] in
/-- The same original kernel integral is smooth in every common-domain chart
on a positive-gap closed cylinder, with signed continuous initial data. -/
theorem compactDataEvolution_common_domain_chart_contDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a₀ b₀ : ℝ}
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel g a₀ b₀ K)
    (Psi : PartialDiffeomorph I I P M ∞) (hsource : Psi.source = univ)
    (f : M → ℝ) (hf : Continuous f)
    {s c d : ℝ} (hs : a₀ ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ b₀)
    (p : P) :
    ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation I p
      (fun t x => compactDataEvolution g K s f t (Psi x))))
      (Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  exact contDiffOn_parabolicEuclideanChartRepresentation _ _ p
    (compactDataEvolution_common_domain_contMDiffOn g K hK Psi hsource f hf hs hsc hcd hd)

variable [I.Boundaryless] [SigmaCompactSpace P]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The original kernel evolution solves the homogeneous chart equation for
its actual tensor pullback metric on the whole closed working cylinder. Only
the later geometric interval needs admission into the source Ricci solution. -/
theorem compactDataEvolution_common_domain_chart_equation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ α b s c d : ℝ}
    (hcarrier : Icc α b ⊆ D.carrier) (hregular : Ioo α b ⊆ D.regular)
    (hαc : α < c) (hcd : c < d) (hdb : d ≤ b) (hbb : b ≤ b₀)
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel S.family.metric a₀ b₀ K)
    (Psi : PartialDiffeomorph I I P M ∞) (hsource : Psi.source = univ)
    (A : ℝ → SmoothRiemannianMetric I P)
    (hA : ∀ t x (v w : TangentSpace I x),
      (A t).inner x v w = (S.family.metric t).inner (Psi x)
        (mfderiv I I (Psi : P → M) x v) (mfderiv I I (Psi : P → M) x w))
    (f : M → ℝ) (hf : Continuous f) (hs : a₀ ≤ s) (hsc : s < c) (p : P) :
    ∀ t ∈ Icc c d, ∀ y ∈ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target),
      cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
          A p i j (parabolicPoint t y)))
        (fun t y => ∑ i, parabolicChartDriftCoefficient A p i (parabolicPoint t y) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (parabolicEuclideanChartRepresentation I p
          (fun t x => compactDataEvolution S.family.metric K s f t (Psi x))) t y = 0 := by
  have hPsi : IsLocalDiffeomorph I I ∞ (Psi : P → M) := fun x =>
    Psi.isLocalDiffeomorphAt I I ∞ (by rw [hsource]; trivial)
  have hmetric (t : ℝ) : A t = localPullMetric (S.family.metric t) Psi hPsi := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    exact (hA t x v w).trans (localPullMetric_inner (S.family.metric t) Psi hPsi x v w).symm
  let Dg := RealTimeInterval.closed α b (hαc.le.trans (hcd.le.trans hdb))
  let Sloc : SolutionOn (I := I) (M := P) Dg := { base.metric := A }
  have hpull : IsSolutionOn ((S.localPullback Psi hPsi).timeRestrict Dg) :=
    isSolutionOn_timeRestrict (hS.localPullback Psi hPsi) hcarrier hregular
  have hSloc : IsSolutionOn Sloc :=
    hpull.congr_metric (fun t _ => (hmetric t).symm)
  let u : ℝ → P → ℝ := fun t x => compactDataEvolution S.family.metric K s f t (Psi x)
  have hu := compactDataEvolution_common_domain_contMDiffOn S.family.metric K hK Psi hsource
    f hf hs hsc hcd (hdb.trans hbb)
  have hcoeff := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    Sloc hSloc hαc (hcd.trans_le hdb) rfl Subset.rfl p
  have hsub : Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ⊆
      Icc c b ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :=
    fun z hz => ⟨⟨hz.1.1, hz.1.2.trans hdb⟩, hz.2⟩
  apply cylinderOperator_eq_zero_closed_of_interior hcd
    ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous)
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      A p i j (parabolicPoint t y)))
    (fun t y => ∑ i, parabolicChartDriftCoefficient A p i (parabolicPoint t y) •
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
    (parabolicEuclideanChartRepresentation I p u)
    (compactDataEvolution_common_domain_chart_contDiffOn S.family.metric K hK Psi hsource
      f hf hs hsc hcd (hdb.trans hbb) p)
    (fun i j => (hcoeff.1 i j).mono hsub) (hcoeff.2.mono hsub)
  intro t ht y hy
  have htcd : t ∈ Icc c d := ⟨ht.1.le, ht.2.le⟩
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨htcd, mem_univ x⟩)
  have hid := cylinderOperator_euclideanChart_eq_intrinsic c d A p u
    (parabolicPoint t y) hus hy
  simp only [parabolicPoint_time, parabolicPoint_space] at hid
  rw [hid]
  let x : P := euclideanChartPoint (I := I) p (parabolicPoint t y)
  have hsrc : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (compactDataEvolution S.family.metric K s f t) :=
    contMDiff_compactDataEvolution_slice hK.smooth.contMDiffOn hs
      (hsc.trans ht.1) (ht.2.le.trans (hdb.trans hbb)) hf
      (HasCompactSupport.of_compactSpace _)
  have heq := laplacian_localPull_of_contMDiffOn (S.family.metric t) Psi hPsi
    isOpen_univ hsrc.contMDiffOn x (mem_univ _)
  have htime := (hK.solvesContinuousData s ⟨hs, hsc.trans (hcd.trans_le (hdb.trans hbb))⟩
    f hf).equation t ⟨hsc.trans ht.1, ht.2.trans_le (hdb.trans hbb)⟩ (Psi x)
  change HasDerivAt (fun t => compactDataEvolution S.family.metric K s f t (Psi x))
    (laplacian (LeviCivita (S.family.metric t)) (S.family.metric t)
      (compactDataEvolution S.family.metric K s f t) (Psi x)) t at htime
  rw [← heq] at htime
  have hlocal : HasDerivAt (fun t => u t x)
      (laplacian (LeviCivita (A t)) (A t) (u t) x) t := by
    simpa only [u, hmetric t, Function.comp_def] using htime
  simpa only [parabolicPoint_time, parabolicPoint_space, x] using
    sub_eq_zero.mpr (hlocal.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t htcd))

/-- The same pulled integral satisfies the intrinsic heat law within the
original closed working interval, including its terminal face. -/
theorem compactDataEvolution_common_domain_heat_equation
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a₀ b₀ α b s c d : ℝ}
    (hcarrier : Icc α b ⊆ D.carrier) (hregular : Ioo α b ⊆ D.regular)
    (hαc : α < c) (hcd : c < d) (hdb : d ≤ b) (hbb : b ≤ b₀)
    (K : KernelFunction M) (hK : IsEvolvingHeatKernel S.family.metric a₀ b₀ K)
    (Psi : PartialDiffeomorph I I P M ∞) (hsource : Psi.source = univ)
    (A : ℝ → SmoothRiemannianMetric I P)
    (hA : ∀ t x (v w : TangentSpace I x),
      (A t).inner x v w = (S.family.metric t).inner (Psi x)
        (mfderiv I I (Psi : P → M) x v) (mfderiv I I (Psi : P → M) x w))
    (f : M → ℝ) (hf : Continuous f) (hs : a₀ ≤ s) (hsc : s < c)
    {t : ℝ} (ht : t ∈ Icc c d) (x : P) :
    HasDerivWithinAt (fun t => compactDataEvolution S.family.metric K s f t (Psi x))
      (laplacian (LeviCivita (A t)) (A t)
        (fun y => compactDataEvolution S.family.metric K s f t (Psi y)) x) (Icc c d) t := by
  let u : ℝ → P → ℝ := fun t x => compactDataEvolution S.family.metric K s f t (Psi x)
  have hu := compactDataEvolution_common_domain_contMDiffOn S.family.metric K hK Psi hsource
    f hf hs hsc hcd (hdb.trans hbb)
  have hslice : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨ht, mem_univ x⟩)
  have htime : ContDiffOn ℝ ∞ (fun t => u t x) (Icc c d) := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact hu.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ ht => ⟨ht, mem_univ _⟩)
  have hdt := (htime t ht).differentiableWithinAt (by simp)
  let z := toEuclidean (extChartAt I x x)
  have hz : (toEuclidean (E := E)).symm z ∈ (extChartAt I x).target := by
    simpa only [z, ContinuousLinearEquiv.symm_apply_apply] using mem_extChartAt_target x
  have hp : euclideanChartPoint (I := I) x (parabolicPoint t z) = x := by
    simp only [euclideanChartPoint, parabolicPoint_space, z,
      ContinuousLinearEquiv.symm_apply_apply, (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have heq := compactDataEvolution_common_domain_chart_equation S hS hcarrier hregular
    hαc hcd hdb hbb K hK Psi hsource A hA f hf hs hsc x t ht z hz
  have h := hasDerivWithinAt_heat_of_cylinder_equation A (fun _ _ => 0) x u
    (parabolicPoint t z) hslice (by simpa only [parabolicPoint_time, hp] using hdt) hz
    (by simpa only [parabolicPoint_time, parabolicPoint_space,
      parabolicChartPotentialCoefficient, zero_mul] using heq)
  simpa only [parabolicPoint_time, hp, zero_mul, add_zero] using h

end RicciFlow.Analysis.Heat.Evolving
