/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import RicciFlow.Geometry.Flow.RicciFlow.Compactness.ClosedForwardEuclideanCoefficients
import RicciFlow.Geometry.Operator.IntrinsicFromClosedParabolicChart
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.ClosedEquationExtension

/-! # The same pointed maps preserve actual forward compact-data heat evolution

The actual original kernel integral and its original sample volume are pulled
through the fixed pointed maps. Its homogeneous heat equation holds on the
original closed working cylinder, including the terminal time. The source
kernel contract produces smoothness and the interior equation; actual Ricci
coefficient smoothness and continuity retain the original terminal face.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Geometry.Flow.Compactness RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  [∀ i, CompactSpace (X.obj i).M]
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)

namespace ClosedPointedFlowLimit

omit [I.Boundaryless] in
private theorem local_compactData_contMDiffOn
    (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    {s c d : ℝ} (hs : -T ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ 0)
    (k n : ℕ) (hn : L.tail k ≤ n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × L.domain k => compactDataEvolution (g (L.subseq n))
        (K (L.subseq n)) s (f (L.subseq n)) z.1 (L.maps.map n z.2.val))
      (Icc c d ×ˢ univ) := by
  apply L.local_pullback_density_contMDiffOn
    (fun i => compactDataEvolution (g i) (K i) s (f i)) ?_ k n hn
  intro i
  have hh := (hK i).smoothPositiveTimeData s ⟨hs, hsc.trans (hcd.trans_le hd)⟩ (f i) (hf i)
  have hsub : Icc c d ×ˢ (univ : Set (X.obj i).M) ⊆ Ioc s 0 ×ˢ univ :=
    fun z hz => ⟨⟨hsc.trans_le hz.1.1, hz.1.2.trans hd⟩, hz.2⟩
  apply (hh.mono hsub).congr
  intro z _
  rfl

omit [I.Boundaryless] in
/-- The actual compact-data integral is smooth in each original pointed chart
on a positive-gap closed cylinder. The kernel, source volume and time are unchanged. -/
theorem compactDataEvolution_local_chart_contDiffOn
    (L : ClosedPointedFlowLimit X g T hT)
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    {s c d : ℝ} (hs : -T ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ 0)
    (k n : ℕ) (hn : L.tail k ≤ n) (p : L.domain k) :
    ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation I p
      (fun t (x : L.domain k) => compactDataEvolution (g (L.subseq n))
        (K (L.subseq n)) s (f (L.subseq n)) t (L.maps.map n x.val))))
      (Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
  exact contDiffOn_parabolicEuclideanChartRepresentation _ _ p
    (L.local_compactData_contMDiffOn K hK f hf hs hsc hcd hd k n hn)

/-- The same original pointed evolution solves the homogeneous cylinder
operator with the actual local pullback metric at every original closed time. -/
theorem compactDataEvolution_local_chart_equation
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    {s c d : ℝ} (hs : -T ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ 0)
    (k n : ℕ) (hn : L.tail k ≤ n) (p : L.domain k) :
    ∀ t ∈ Icc c d, ∀ y ∈ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target),
      cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
        (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
          (L.localMetric k n) p i j (parabolicPoint t y)))
        (fun t y => ∑ i, parabolicChartDriftCoefficient
          (L.localMetric k n) p i (parabolicPoint t y) •
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
        (parabolicEuclideanChartRepresentation I p
          (fun t (x : L.domain k) => compactDataEvolution (g (L.subseq n))
            (K (L.subseq n)) s (f (L.subseq n)) t (L.maps.map n x.val))) t y = 0 := by
  let u : ℝ → L.domain k → ℝ := fun t x =>
    compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s (f (L.subseq n))
      t (L.maps.map n x.val)
  have hu := L.local_compactData_contMDiffOn K hK f hf hs hsc hcd hd k n hn
  have hcoeff := contDiffOn_forward_euclidean_heat_coefficients_closed_window
    ({ base.metric := L.localMetric k n } : SolutionOn (I := I) (M := L.domain k)
      (RealTimeInterval.closed (-T) 0 (by linarith)))
    (L.localMetric_isSolutionOn hg k n) (hs.trans_lt hsc) (hcd.trans_le hd)
    rfl Subset.rfl p
  have hsub : Icc c d ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) ⊆
      Icc c 0 ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :=
    fun z hz => ⟨⟨hz.1.1, hz.1.2.trans hd⟩, hz.2⟩
  apply cylinderOperator_eq_zero_closed_of_interior hcd
    ((isOpen_extChartAt_target p).preimage (toEuclidean (E := E)).symm.continuous)
    (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
    (fun t y => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
      (L.localMetric k n) p i j (parabolicPoint t y)))
    (fun t y => ∑ i, parabolicChartDriftCoefficient (L.localMetric k n) p i
      (parabolicPoint t y) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
    (parabolicEuclideanChartRepresentation I p u)
    (L.compactDataEvolution_local_chart_contDiffOn K hK f hf hs hsc hcd hd k n hn p)
    (fun i j => (hcoeff.1 i j).mono hsub) (hcoeff.2.mono hsub)
  intro t ht y hy
  have htcd : t ∈ Icc c d := ⟨ht.1.le, ht.2.le⟩
  have hus : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨htcd, mem_univ x⟩)
  have hid := cylinderOperator_euclideanChart_eq_intrinsic c d (L.localMetric k n) p u
    (parabolicPoint t y) hus hy
  simp only [parabolicPoint_time, parabolicPoint_space] at hid
  rw [hid]
  let x : L.domain k := euclideanChartPoint (I := I) p (parabolicPoint t y)
  have hsrc : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s (f (L.subseq n)) t) :=
    contMDiff_compactDataEvolution_slice (hK (L.subseq n)).smooth.contMDiffOn hs
      (hsc.trans ht.1) (ht.2.le.trans hd) (hf (L.subseq n))
      (HasCompactSupport.of_compactSpace _)
  have heq := laplacian_localPull_of_contMDiffOn (g (L.subseq n) t)
    (L.localMap k n hn) (L.localDiffeomorph k n hn) isOpen_univ
    hsrc.contMDiffOn x (mem_univ _)
  have htime := ((hK (L.subseq n)).solvesContinuousData s
    ⟨hs, hsc.trans (hcd.trans_le hd)⟩ (f (L.subseq n)) (hf (L.subseq n))).equation
      t ⟨hsc.trans ht.1, ht.2.trans_le hd⟩ (L.localMap k n hn x)
  change HasDerivAt (fun t => compactDataEvolution (g (L.subseq n))
      (K (L.subseq n)) s (f (L.subseq n)) t (L.localMap k n hn x))
    (laplacian (LeviCivita (g (L.subseq n) t)) (g (L.subseq n) t)
      (compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s (f (L.subseq n)) t)
      (L.localMap k n hn x)) t at htime
  rw [← heq] at htime
  have hlocal : HasDerivAt (fun t => u t x)
      (laplacian (LeviCivita (L.localMetric k n t)) (L.localMetric k n t) (u t) x) t := by
    simpa only [u, L.localMetric_eq_pullback k n hn, Function.comp_def,
      L.localMap_eq k n hn] using htime
  simpa only [parabolicPoint_time, parabolicPoint_space, x] using
    sub_eq_zero.mpr (hlocal.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t htcd))

/-- Recover the actual intrinsic within-time heat law for the same pulled
kernel integral, including both working faces and the original terminal time. -/
theorem compactDataEvolution_local_heat_equation
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (K : ∀ i, KernelFunction (X.obj i).M)
    (hK : ∀ i, IsEvolvingHeatKernel (g i) (-T) 0 (K i))
    (f : ∀ i, (X.obj i).M → ℝ) (hf : ∀ i, Continuous (f i))
    {s c d : ℝ} (hs : -T ≤ s) (hsc : s < c) (hcd : c < d) (hd : d ≤ 0)
    (k n : ℕ) (hn : L.tail k ≤ n) {t : ℝ} (ht : t ∈ Icc c d) (x : L.domain k) :
    HasDerivWithinAt
      (fun t => compactDataEvolution (g (L.subseq n)) (K (L.subseq n))
        s (f (L.subseq n)) t (L.maps.map n x.val))
      (laplacian (LeviCivita (L.localMetric k n t)) (L.localMetric k n t)
        (fun y : L.domain k => compactDataEvolution (g (L.subseq n)) (K (L.subseq n))
          s (f (L.subseq n)) t (L.maps.map n y.val)) x) (Icc c d) t := by
  let u : ℝ → L.domain k → ℝ := fun t x =>
    compactDataEvolution (g (L.subseq n)) (K (L.subseq n)) s (f (L.subseq n))
      t (L.maps.map n x.val)
  have hu := L.local_compactData_contMDiffOn K hK f hf hs hsc hcd hd k n hn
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
  have heq := L.compactDataEvolution_local_chart_equation hg K hK f hf
    hs hsc hcd hd k n hn x t ht z hz
  have h := hasDerivWithinAt_heat_of_cylinder_equation (L.localMetric k n)
    (fun _ _ => 0) x u (parabolicPoint t z) hslice
    (by simpa only [parabolicPoint_time, hp] using hdt) hz
    (by simpa only [parabolicPoint_time, parabolicPoint_space,
      parabolicChartPotentialCoefficient, zero_mul] using heq)
  simpa only [parabolicPoint_time, hp, zero_mul, add_zero] using h

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
