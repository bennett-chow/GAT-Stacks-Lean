import SpinCIndex.evidence.ProFramedBranchConsumer
import IndexTheory.SpinCIndex.ExponentialDensity
import DifferentialGeometry.Geometry.Comparison.Volume.ExponentialDensity

/-! The SAME joint branch's framed slices and their actual normalized densities.
No raw center density is set to one; the frame determinant cancels in the ratio. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedDensityConsumer

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)

/-- The actual slice of this ONE joint branch in the SAME moving metric frame. -/
def framedSlice (p : M) : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
  exponentialChartInFrame (B.fixed p) ((q p).toContinuousLinearEquiv g).symm

/-- Its actual normalized metric density, before any heat coefficient calculation. -/
def framedDensity (z : M × E) : ℝ :=
  paramDensity g (framedSlice g hEnorm q B z.1) z.2 /
    paramDensity g (framedSlice g hEnorm q B z.1) 0

/-- The same branch's output-coordinate ratio used by the pinned joint-density producer. -/
def branchDensity (z : M × M) : ℝ :=
  paramDensity g (B.fixed z.1).hom ((B.fixed z.1).inv z.2) /
    paramDensity g (B.fixed z.1).hom 0

theorem framedSlice_source_iff (p : M) (v : E) :
    v ∈ (framedSlice g hEnorm q B p).source ↔
      originalFrameInverse g q (p, v) ∈ B.hom.source := by
  rw [framedSlice, exponentialChartInFrame_source]
  change _ ∈ (B.fixed p).hom.source ↔ _
  rw [B.fixed_source]
  rfl

/-- Even the total forward maps are the SAME actual intrinsic exponential. -/
theorem framedSlice_apply (p : M) (v : E) :
    framedSlice g hEnorm q B p v = (framedExponential g hEnorm q (p, v)).2 := rfl

/-- On the actual branch domain the inverse frame is evaluated at the original center. -/
theorem framedSlice_inverse (p y : M) (hy : (p, y) ∈ B.dom) :
    (framedSlice g hEnorm q B p).symm y = (framedBranchInverse g hEnorm q B (p, y)).2 := by
  have hp := B.proj_eq hy
  change (q p).toContinuousLinearEquiv g (B.inv (p, y)).snd =
    (q (B.inv (p, y)).proj).toContinuousLinearEquiv g (B.inv (p, y)).snd
  rw [hp]

/-- The actual frame-normalized ratio equals the SAME joint output ratio. -/
theorem framedDensity_eq_branch (p : M) (v : E)
    (h₀ : originalFrameInverse g q (p, 0) ∈ B.hom.source)
    (hv : originalFrameInverse g q (p, v) ∈ B.hom.source) :
    framedDensity g hEnorm q B (p, v) =
      branchDensity g hEnorm B (framedExponential g hEnorm q (p, v)) := by
  let L := ((q p).toContinuousLinearEquiv g).symm.trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) p)
  have hzero' : L 0 ∈ (B.fixed p).hom.source :=
    ((framedSlice_source_iff g hEnorm q B p 0).mpr h₀).2
  have hzero : (0 : E) ∈ (B.fixed p).hom.source := by
    simpa only [map_zero] using hzero'
  have hs := (framedSlice_source_iff g hEnorm q B p v).mpr hv
  have hr := exponentialChartInFrame_density_ratio (B.fixed p)
    ((q p).toContinuousLinearEquiv g).symm hzero hs
  change framedDensity g hEnorm q B (p, v) = _ at hr
  rw [hr]
  have hi := (B.fixed p).hom.left_inv
    (show tangentSpaceModelContinuousLinearEquiv (I := I) p
      (((q p).toContinuousLinearEquiv g).symm v) ∈ (B.fixed p).hom.source from
        (show v ∈ (framedSlice g hEnorm q B p).source from hs).2)
  change (B.fixed p).inv (framedExponential g hEnorm q (p, v)).2 = L v at hi
  change paramDensity g (B.fixed p).hom (L v) / paramDensity g (B.fixed p).hom 0 =
    paramDensity g (B.fixed p).hom ((B.fixed p).inv (framedExponential g hEnorm q (p, v)).2) /
      paramDensity g (B.fixed p).hom 0
  rw [hi]

/-- The actual common source gives the SAME fixed slice a prescribed open-ball
source, without replacing its forward or inverse map. -/
theorem framedSlice_restrict_source (p : M) {r : ℝ}
    (hsrc : ∀ v ∈ Metric.ball (0 : E) r, originalFrameInverse g q (p, v) ∈ B.hom.source) :
    (restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) r)
      Metric.isOpen_ball).source = Metric.ball (0 : E) r := by
  rw [restrictChart_source]
  exact inter_eq_right.mpr (fun v hv => (framedSlice_source_iff g hEnorm q B p v).mpr (hsrc v hv))

/-- Construct ONE common family with its actual positive normalized density.
All domain maps and inverse laws come from the same branch and metric frame;
the joint density domain is selected BEFORE the closed-ball shrinking. -/
theorem originalFramedDensity_exists {U : Set M} (hU : IsOpen U) (hcU : c ∈ U)
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    let F := framedExponential g hEnorm q
    let R := framedBranchInverse g hEnorm q B
    let J := framedDensity g hEnorm q B
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧ D ⊆ B.dom ∧
        MapsTo (originalFrameInverse g q) (S ×ˢ Metric.closedBall (0 : E) (4 * r)) B.hom.source ∧
        D = F '' (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ F (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ R D ∧
        MapsTo F (S ×ˢ Metric.ball (0 : E) (4 * r)) D ∧
        MapsTo R D (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        LeftInvOn R F (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧ RightInvOn R F D ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ J (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        (∀ z ∈ S ×ˢ Metric.ball (0 : E) (4 * r), 0 < J z) ∧
        (∀ p ∈ S, J (p, 0) = 1) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ (branchDensity g hEnorm B) D := by
  let F := framedExponential g hEnorm q
  let R := framedBranchInverse g hEnorm q B
  let J := framedDensity g hEnorm q B
  obtain ⟨V₀, hV₀, hcV₀, _, hpos, hdensity⟩ := B.exists_contMDiffOn_paramDensity_ratio_fixed
  obtain ⟨S, hS, hcS, hSU, r, hr, D, hD, hcD, hDV, _, hXi, hFV,
      hDimage, hF, hR, hFD, hRD, hleft, hright⟩ :=
    originalFramedBranch_exists g hEnorm q B hU hcU hq isOpen_univ (mem_univ (c, (0 : E)))
      hV₀ hcV₀
  let T := S ×ˢ Metric.ball (0 : E) (4 * r)
  have h₀ (p : M) (hp : p ∈ S) : originalFrameInverse g q (p, 0) ∈ B.hom.source :=
    hXi ⟨hp, Metric.mem_closedBall_self (by positivity)⟩
  have hJ (z : M × E) (hz : z ∈ T) : J z = branchDensity g hEnorm B (F z) :=
    framedDensity_eq_branch g hEnorm q B z.1 z.2 (h₀ z.1 hz.1)
      (hXi ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩)
  have hFV' : MapsTo F T V₀ := fun z hz => hFV ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩
  have hJsmooth : ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ J T :=
    (hdensity.comp hF hFV').congr hJ
  have hJpos (z : M × E) (hz : z ∈ T) : 0 < J z := by
    rw [hJ z hz]
    exact hpos (F z) (hFV' hz)
  have hJzero (p : M) (hp : p ∈ S) : J (p, 0) = 1 := by
    have hpositive := hJpos (p, 0) ⟨hp, Metric.mem_ball_self (by positivity)⟩
    have hn : paramDensity g (framedSlice g hEnorm q B p) 0 ≠ 0 := by
      intro he
      change 0 < paramDensity g (framedSlice g hEnorm q B p) 0 /
        paramDensity g (framedSlice g hEnorm q B p) 0 at hpositive
      rw [he, zero_div] at hpositive
      exact (lt_irrefl 0) hpositive
    exact div_self hn
  exact ⟨S, hS, hcS, hSU, r, hr, D, hD, hcD, (fun z hz => (hDV hz).1),
    hXi, hDimage, hF, hR, hFD, hRD, hleft, hright, hJsmooth, hJpos, hJzero,
    hdensity.mono (fun z hz => (hDV hz).2)⟩

/-- The constructed geometry has exactly the joint Phi/Psi/J domain inputs
used by the original parameterized heat recursion. Spinor output frames,
connection smoothness and the global-square potential are separate inputs. -/
theorem originalFramedRecursionGeometry_exists {U : Set M} (hU : IsOpen U) (hcU : c ∈ U)
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    let Φ : M → E → M := fun p => framedSlice g hEnorm q B p
    let Ψ : M → M → E := fun p => (framedSlice g hEnorm q B p).symm
    let J : M → E → ℝ := fun p v => framedDensity g hEnorm q B (p, v)
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧ D ⊆ B.dom ∧
        StarConvex ℝ 0 (Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ (Function.uncurry Φ) (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞ (Function.uncurry Ψ) D ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        (∀ z ∈ S ×ˢ Metric.ball (0 : E) (4 * r), 0 < J z.1 z.2) ∧
        MapsTo (fun z : M × E => (z.1, Φ z.1 z.2)) (S ×ˢ Metric.ball (0 : E) (4 * r)) D ∧
        MapsTo (fun z : M × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        (∀ p ∈ S, Φ p 0 = p ∧ J p 0 = 1 ∧
          (restrictChart (framedSlice g hEnorm q B p) (Metric.ball (0 : E) (4 * r))
            Metric.isOpen_ball).source = Metric.ball (0 : E) (4 * r)) := by
  obtain ⟨S, hS, hcS, hSU, r, hr, D, hD, hcD, hDB, hXi, _, hF, hR,
      hFD, hRD, _, _, hJ, hJpos, hJzero, _⟩ :=
    originalFramedDensity_exists g hEnorm q B hU hcU hq
  have hPsi : ContMDiffOn (I.prod I) 𝓘(ℝ, E) ∞
      (fun z : M × M => (framedSlice g hEnorm q B z.1).symm z.2) D :=
    (contMDiff_snd.comp_contMDiffOn hR).congr
      (fun z hz => framedSlice_inverse g hEnorm q B z.1 z.2 (hDB hz))
  refine ⟨S, hS, hcS, hSU, r, hr, D, hD, hcD, hDB,
    (convex_ball (0 : E) (4 * r)).starConvex (Metric.mem_ball_self (by positivity)),
    contMDiff_snd.comp_contMDiffOn hF, hPsi, hJ, hJpos, hFD, ?_, ?_⟩
  · intro z hz
    have he : (z.1, (framedSlice g hEnorm q B z.1).symm z.2) =
        framedBranchInverse g hEnorm q B z :=
      Prod.ext (framedBranchInverse_fst g hEnorm q B (hDB hz)).symm
        (framedSlice_inverse g hEnorm q B z.1 z.2 (hDB hz))
    change (z.1, (framedSlice g hEnorm q B z.1).symm z.2) ∈ _
    rw [he]
    exact hRD hz
  · intro p hp
    refine ⟨congrArg Prod.snd (framedExponential_zero g hEnorm q p), hJzero p hp, ?_⟩
    exact framedSlice_restrict_source g hEnorm q B p
      (fun v hv => hXi ⟨hp, Metric.ball_subset_closedBall hv⟩)

#check @framedSlice
#print axioms framedSlice
#check @framedDensity
#print axioms framedDensity
#check @branchDensity
#print axioms branchDensity
#check @framedSlice_source_iff
#print axioms framedSlice_source_iff
#check @framedSlice_apply
#print axioms framedSlice_apply
#check @framedSlice_inverse
#print axioms framedSlice_inverse
#check @framedDensity_eq_branch
#print axioms framedDensity_eq_branch
#check @framedSlice_restrict_source
#print axioms framedSlice_restrict_source
#check @originalFramedDensity_exists
#print axioms originalFramedDensity_exists
#check @originalFramedRecursionGeometry_exists
#print axioms originalFramedRecursionGeometry_exists

end IndexTheory.SpinCIndex.ProFramedDensityConsumer
