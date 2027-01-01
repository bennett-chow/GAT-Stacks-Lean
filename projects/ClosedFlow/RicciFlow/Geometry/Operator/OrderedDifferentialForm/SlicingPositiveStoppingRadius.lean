/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.SlicingStoppingCostWindows
import RicciFlow.Bamler.Structure.SplittingGramBandContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-! # A positive stopping radius for the actual original two-prefix tests

The actual raw numerator and both actual half-age denominators vary
continuously on every compact positive radius interval. A greatest zero
then gives equality at a positive stop and strict passage at every larger
radius; neither a measurable stopping function nor behavior at zero is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
open private RicciFlow.Bamler.Structure.continuousOn_moving_band_integral from
  RicciFlow.Bamler.Structure.SplittingGramBandContinuity
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- The difference between the single actual raw numerator and the
smaller of the two actual SCALE-NORMALIZED prefix-denominator budgets.
The inverse squared radius is essential for scale-independent charge at a stop. -/
def twoCoordinateStoppingDefect (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (y : Fin 2 → ℝ → M → ℝ) (T : ℝ) (p : M) (σ r : ℝ) : ℝ :=
  let ν := fun t => conjugateKernelMeasure g K T p t
  twoCoordinateStoppingCost g K y T p (T - r ^ 2) (T - σ * r ^ 2) -
    (σ / r ^ 2) * min
      (∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
        regularizedGradientLength g (y 0) 0 t x ∂ν t)
      (∫ t in (T - r ^ 2)..(T - r ^ 2 / 2), ∫ x,
        regularizedOrderedTwoJacobian g y 0 t x ∂ν t)
end RicciFlow.Geometry.Operator
namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Continuity of the actual stopping defect on a compact positive radius
interval, derived from the original source, coordinates and kernel. -/
theorem IsSolutionOn.continuousOn_twoCoordinateStoppingDefect
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    {K : KernelFunction M} {a b T σ rlo rhi : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hrlo : 0 < rlo) (hrange : rlo ≤ rhi)
    (ha : a ≤ T - rhi ^ 2) (hTb : T ≤ b)
    (hwindow : Icc (T - rhi ^ 2) (T - σ * rlo ^ 2) ⊆ Icc (-4 : ℝ) (-1 / 2))
    (p : M) :
    ContinuousOn (twoCoordinateStoppingDefect S.base.metric K y T p σ) (Icc rlo rhi) := by
  let g := S.base.metric
  let D := Icc (-4 : ℝ) (-1 / 2)
  let c := T - rhi ^ 2
  let e := T - σ * rlo ^ 2
  let ν := fun t => conjugateKernelMeasure g K T p t
  let U1 := regularizedGradientLength g (y 0) 0
  let U2 := regularizedOrderedTwoJacobian g y 0
  let A := fun t x => |metricScalarAt (g t) x| * U2 t x
  let Hsum := fun t x => normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
    normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x)
  let l := fun r : ℝ => T - r ^ 2
  let u := fun r : ℝ => T - σ * r ^ 2
  let m := fun r : ℝ => T - r ^ 2 / 2
  have hrhi : 0 < rhi := hrlo.trans_le hrange
  have hsqlo : rlo ^ 2 ≤ rhi ^ 2 := (sq_le_sq₀ hrlo.le hrhi.le).2 hrange
  have heT : e < T := sub_lt_self T (mul_pos hσ.1 (sq_pos_of_pos hrlo))
  have hce : c ≤ e := by
    have hh := mul_le_mul_of_nonneg_right (by linarith only [hσ.2] : σ ≤ 1)
      (sq_nonneg rlo)
    dsimp only [c, e]
    nlinarith only [hh, hsqlo]
  have htime : Icc c e ⊆ Icc a T := Icc_subset_Icc ha heT.le
  have haT : a < T := ha.trans_lt (hce.trans_lt heT)
  have hgD := hS.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hU1 := regularizedGradientLength_continuousOn g (y 0) hgD (hy 0) 0
  have hU2 := regularizedOrderedTwoJacobian_continuousOn g y hgD hy 0
  have hAc : ContinuousOn (Function.uncurry A) (D ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hgD.contMDiffOn).continuousOn.abs.mul hU2
  have hHc (i : Fin 2) := hessTensorAt_normSq_family_continuousOn g
    (uniqueDiffOn_Icc (by norm_num : (-4 : ℝ) < -1 / 2)) hgD.contMDiffOn
    (hS.smoothMetric.metricTensor_cont.mono (hJ.trans J.regular_subset)) (y i) (hy i)
  have hHsumc : ContinuousOn (Function.uncurry Hsum) (D ×ˢ univ) :=
    (hHc 0).add (hHc 1)
  have hFc (F : ℝ → M → ℝ)
      (hF : ContinuousOn (Function.uncurry F) (D ×ˢ univ)) :
      ContinuousOn (fun t => ∫ x, F t x ∂ν t) (Icc c e) :=
    hK.continuousOn_conjugate_moving_integral hg haT hTb p htime F
      (hF.mono (prod_mono hwindow Subset.rfl))
  have hmap (factor : ℝ) (hfactor : factor ∈ Icc σ 1) (r : ℝ) (hr : r ∈ Icc rlo rhi) :
      T - factor * r ^ 2 ∈ Icc c e := by
    have hsq1 := (sq_le_sq₀ hrlo.le (hrlo.trans_le hr.1).le).2 hr.1
    have hsq2 := (sq_le_sq₀ (hrlo.trans_le hr.1).le hrhi.le).2 hr.2
    have hb1 := mul_le_mul_of_nonneg_right hfactor.2 (sq_nonneg r)
    have hb2 := mul_le_mul_of_nonneg_left hsq1 hσ.1.le
    have hb3 := mul_le_mul_of_nonneg_right hfactor.1 (sq_nonneg r)
    dsimp only [c, e]
    constructor <;> nlinarith only [hb1, hb2, hb3, hsq2]
  have hmapl : MapsTo l (Icc rlo rhi) (Icc c e) := by
    intro r hr
    simpa only [l, one_mul] using hmap 1 ⟨by linarith only [hσ.2], le_rfl⟩ r hr
  have hmapu : MapsTo u (Icc rlo rhi) (Icc c e) :=
    hmap σ ⟨le_rfl, by linarith only [hσ.2]⟩
  have hmapm : MapsTo m (Icc rlo rhi) (Icc c e) := by
    intro r hr
    simpa only [m, div_eq_mul_inv, mul_comm, one_mul] using
      hmap (1 / 2) ⟨hσ.2, by norm_num⟩ r hr
  have hl : Continuous l := by dsimp only [l]; fun_prop
  have hu : Continuous u := by dsimp only [u]; fun_prop
  have hm : Continuous m := by dsimp only [m]; fun_prop
  have hmoving (F : ℝ → ℝ) (hF : ContinuousOn F (Icc c e))
      (v z : ℝ → ℝ) (hv : Continuous v) (hz : Continuous z)
      (hvmap : MapsTo v (Icc rlo rhi) (Icc c e))
      (hzmap : MapsTo z (Icc rlo rhi) (Icc c e)) :
      ContinuousOn (fun r => ∫ t in v r..z r, F t) (Icc rlo rhi) :=
    RicciFlow.Bamler.Structure.continuousOn_moving_band_integral (P := ℝ) hce
      (fun _ t => F t)
      (hF.comp continuous_snd.continuousOn (fun q hq => hq.2)) v z hv hz
      (fun r hr => ⟨hvmap hr, hzmap hr⟩)
  have hIA := hmoving _ (hFc A hAc) l u hl hu hmapl hmapu
  have hIH := hmoving _ (hFc Hsum hHsumc) l u hl hu hmapl hmapu
  have hF1 := hFc U1 hU1
  have hF2 := hFc U2 hU2
  have h1l := hF1.comp hl.continuousOn hmapl
  have h1u := hF1.comp hu.continuousOn hmapu
  have h2l := hF2.comp hl.continuousOn hmapl
  have h2u := hF2.comp hu.continuousOn hmapu
  have hM1 := hmoving _ hF1 l m hl hm hmapl hmapm
  have hM2 := hmoving _ hF2 l m hl hm hmapl hmapm
  have hratio : ContinuousOn (fun r : ℝ => σ / r ^ 2) (Icc rlo rhi) :=
    continuousOn_const.div (continuousOn_id.pow 2)
      (fun r hr => pow_ne_zero 2 (ne_of_gt (hrlo.trans_le hr.1)))
  have hh := (((hIA.add (hIH.const_mul 2)).add (h1l.sub h1u)).add (h2l.sub h2u)).sub
    (hratio.mul (hM1.inf hM2))
  exact hh

private theorem exists_last_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (ha : 0 < f a) (hb : f b < 0) :
    ∃ r ∈ Ioo a b, f r = 0 ∧ ∀ s ∈ Ioc r b, f s < 0 := by
  let F := fun r : ℝ => f (projIcc a b hab.le r).val
  have hF : Continuous F := hf.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun r => (projIcc a b hab.le r).property)
  have heq (r : ℝ) (hr : r ∈ Icc a b) : F r = f r := by
    simp only [F, projIcc_of_mem hab.le hr]
  let Z := Icc a b ∩ F ⁻¹' {0}
  have hZ : IsCompact Z := isCompact_Icc.inter_right
    (isClosed_singleton.preimage hF)
  obtain ⟨r0, hr0, hzero⟩ := intermediate_value_Icc' hab.le hf ⟨hb.le, ha.le⟩
  have hne : Z.Nonempty := by
    refine ⟨r0, hr0, ?_⟩
    change F r0 = 0
    rw [heq r0 hr0]
    exact hzero
  obtain ⟨r, hrZ, hgreat⟩ := hZ.exists_isGreatest hne
  have hr : r ∈ Icc a b := hrZ.1
  have hfr : f r = 0 := by
    simpa only [mem_preimage, mem_singleton_iff, heq r hr] using hrZ.2
  have hra : a < r := by
    apply lt_of_le_of_ne hr.1
    intro he
    subst r
    linarith only [ha, hfr]
  have hrb : r < b := by
    apply lt_of_le_of_ne hr.2
    intro he
    subst r
    linarith only [hb, hfr]
  refine ⟨r, ⟨hra, hrb⟩, hfr, ?_⟩
  intro s hs
  by_contra hnot
  have hfs : 0 ≤ f s := le_of_not_gt hnot
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Icc' hs.2
    (hf.mono (Icc_subset_Icc (hr.1.trans hs.1.le) le_rfl)) ⟨hb.le, hfs⟩
  have hzb : z ∈ Icc a b := ⟨(hr.1.trans hs.1.le).trans hz.1, hz.2⟩
  have hzZ : z ∈ Z := by
    refine ⟨hzb, ?_⟩
    change F z = 0
    rw [heq z hzb]
    exact hfz
  exact (not_le_of_gt (hs.1.trans_le hz.1)) (hgreat hzZ)
/-- A failed original two-prefix test below a passing top scale produces
an actual positive equality scale and strict passage at every larger scale.
The stopping radius need not be measurable as a function of the pole. -/
theorem IsSolutionOn.exists_positive_twoCoordinateStoppingRadius
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ)
    (hJ : Icc (-4 : ℝ) (-1 / 2) ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc (-4 : ℝ) (-1 / 2) ×ˢ (univ : Set M)))
    {K : KernelFunction M} {a b T σ rlo rhi : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hσ : σ ∈ Ioc (0 : ℝ) (1 / 2)) (hrlo : 0 < rlo) (hrange : rlo ≤ rhi)
    (ha : a ≤ T - rhi ^ 2) (hTb : T ≤ b)
    (hwindow : Icc (T - rhi ^ 2) (T - σ * rlo ^ 2) ⊆ Icc (-4 : ℝ) (-1 / 2))
    (p : M)
    (hbad : 0 < twoCoordinateStoppingDefect S.base.metric K y T p σ rlo)
    (htop : twoCoordinateStoppingDefect S.base.metric K y T p σ rhi < 0) :
    ∃ r ∈ Ioo rlo rhi,
      twoCoordinateStoppingDefect S.base.metric K y T p σ r = 0 ∧
      ∀ R ∈ Ioc r rhi, twoCoordinateStoppingDefect S.base.metric K y T p σ R < 0 := by
  have hlt : rlo < rhi := lt_of_le_of_ne hrange (by
    intro he
    rw [he] at hbad
    linarith only [hbad, htop])
  exact exists_last_zero hlt
    (hS.continuousOn_twoCoordinateStoppingDefect y hJ hy hK hg hσ hrlo hrange
      ha hTb hwindow p) hbad htop
end DifferentialGeometry.PDE.RicciFlow
