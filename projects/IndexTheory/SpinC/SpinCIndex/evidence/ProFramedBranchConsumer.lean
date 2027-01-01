import SpinCIndex.evidence.ProMetricCoframeFamilyConsumer
import DifferentialGeometry.Geometry.Exponential.BranchTrivialization

/-! A common original exponential domain in the SAME moving metric coframe.
Keep one joint diagonal inverse branch; no independent center-wise choices.
Open product shrinking supplies a closed-ball margin for the entire family. -/

noncomputable section
open Bundle DifferentialGeometry Set Filter
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFramedBranchConsumer

/-- One open product neighborhood contains a common CLOSED model ball,
with the stated factor-four margin, for every retained center. -/
theorem exists_open_closedBall_product {P V : Type*} [TopologicalSpace P]
    [NormedAddCommGroup V] {W : Set (P × V)} (hW : IsOpen W)
    {c : P} (hcW : (c, (0 : V)) ∈ W) :
    ∃ S : Set P, IsOpen S ∧ c ∈ S ∧ ∃ r : ℝ, 0 < r ∧
      S ×ˢ Metric.closedBall (0 : V) (4 * r) ⊆ W := by
  obtain ⟨A, hA, T, hT, hAT⟩ := mem_nhds_prod_iff.mp (hW.mem_nhds hcW)
  obtain ⟨S, hSA, hS, hcS⟩ := mem_nhds_iff.mp hA
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨S, hS, hcS, ε / 8, by positivity, ?_⟩
  intro z hz
  apply hAT
  refine ⟨hSA hz.1, hεT ?_⟩
  have hv := Metric.mem_closedBall.mp hz.2
  apply Metric.mem_ball.mpr
  linarith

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
  (q : ∀ p, MetricTangentCoframe g p)

/-- The actual exponential in the SAME original moving metric frame. -/
def framedExponential (z : M × E) : M × M :=
  (z.1, expMapIntrinsic g hEnorm z.1 (((q z.1).toContinuousLinearEquiv g).symm z.2))

/-- Inverse coordinates use the SAME branch, evaluated at its own actual
base point. The branch projection law later identifies that point with z.1. -/
def framedBranchInverse {c : M} (B : DiagonalInverseBranch g hEnorm c)
    (z : M × M) : M × E := originalFrameForward g q (B.inv z)

theorem framedExponential_contMDiffOn {U : Set M}
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U) :
    ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞
      (framedExponential g hEnorm q) (U ×ˢ univ) := by
  exact contMDiffOn_fst.prodMk ((intrinsicExp_smooth g hEnorm).comp_contMDiffOn
    (originalFrameInverse_contMDiffOn g q hq))

theorem framedExponential_zero (p : M) : framedExponential g hEnorm q (p, 0) = (p, p) := by
  change (p, expMapIntrinsic g hEnorm p (((q p).toContinuousLinearEquiv g).symm 0)) = _
  rw [map_zero, expMapIntrinsic_zero]

/-- The inverse retains the actual center; no new fiber identification is chosen. -/
theorem framedBranchInverse_fst {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {z : M × M} (hz : z ∈ B.dom) :
    (framedBranchInverse g hEnorm q B z).1 = z.1 := B.proj_eq hz

/-- From ONE actual joint branch and the SAME smooth metric coframes, construct
one common ball and joint output domain. Arbitrary open source/output constraints
are retained on the entire closed ball, so density and cutoff margins can be
inserted before shrinking. Neither inverse map nor its domain laws is assumed. -/
theorem originalFramedBranch_exists {c : M}
    (B : DiagonalInverseBranch g hEnorm c) {U : Set M} (hU : IsOpen U) (hcU : c ∈ U)
    (hq : ∀ w : E, ContMDiffOn I I.tangent ∞
      (fun p => (⟨p, ((q p).toContinuousLinearEquiv g).symm w⟩ : TangentBundle I M)) U)
    {W : Set (M × E)} (hW : IsOpen W) (hcW : (c, (0 : E)) ∈ W)
    {V₀ : Set (M × M)} (hV₀ : IsOpen V₀) (hcV₀ : (c, c) ∈ V₀) :
    let F := framedExponential g hEnorm q
    let R := framedBranchInverse g hEnorm q B
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ S ⊆ U ∧ ∃ r : ℝ, 0 < r ∧
      ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧ D ⊆ B.dom ∩ V₀ ∧
        S ×ˢ Metric.closedBall (0 : E) (4 * r) ⊆ W ∧
        MapsTo (originalFrameInverse g q) (S ×ˢ Metric.closedBall (0 : E) (4 * r)) B.hom.source ∧
        MapsTo F (S ×ˢ Metric.closedBall (0 : E) (4 * r)) V₀ ∧
        D = F '' (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ F (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ R D ∧
        MapsTo F (S ×ˢ Metric.ball (0 : E) (4 * r)) D ∧
        MapsTo R D (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧
        LeftInvOn R F (S ×ˢ Metric.ball (0 : E) (4 * r)) ∧ RightInvOn R F D := by
  let F := framedExponential g hEnorm q
  let R := framedBranchInverse g hEnorm q B
  let A := (originalMetricFrameChart g q hU hq).toOpenPartialHomeomorph.trans B.hom
  have hF : ContMDiffOn (I.prod 𝓘(ℝ, E)) (I.prod I) ∞ F (U ×ˢ univ) :=
    framedExponential_contMDiffOn g hEnorm q hq
  have hAF : EqOn A F A.source := by
    intro z hz
    exact B.hom_eq hz.2
  let Q := (A.source ∩ W) ∩ F ⁻¹' V₀
  have hQ : IsOpen Q := by
    apply (hF.continuousOn.mono (fun z hz => hz.1.1)).isOpen_inter_preimage
      (A.open_source.inter hW) hV₀
  have hcA : (c, (0 : E)) ∈ A.source := by
    refine ⟨⟨hcU, mem_univ _⟩, ?_⟩
    change (⟨c, ((q c).toContinuousLinearEquiv g).symm 0⟩ : TangentBundle I M) ∈ B.hom.source
    rw [map_zero]
    exact B.zero_mem
  have hcQ : (c, (0 : E)) ∈ Q := by
    refine ⟨⟨hcA, hcW⟩, ?_⟩
    change framedExponential g hEnorm q (c, 0) ∈ V₀
    rw [framedExponential_zero]
    exact hcV₀
  obtain ⟨S, hS, hcS, r, hr, hclosed⟩ := exists_open_closedBall_product hQ hcQ
  let T := S ×ˢ Metric.ball (0 : E) (4 * r)
  have hTQ : T ⊆ Q := fun z hz => hclosed ⟨hz.1, Metric.ball_subset_closedBall hz.2⟩
  have hTA : T ⊆ A.source := fun z hz => (hTQ hz).1.1
  have hTU : T ⊆ U ×ˢ univ := fun z hz => (hTA hz).1
  have hSU : S ⊆ U := by
    intro p hp
    have ha : (p, (0 : E)) ∈ A.source :=
      (hclosed ⟨hp, Metric.mem_closedBall_self (by positivity)⟩).1.1
    exact ha.1.1
  let D := A '' T
  have hDopen : IsOpen D := A.isOpen_image_of_subset_source (hS.prod Metric.isOpen_ball) hTA
  have hcT : (c, (0 : E)) ∈ T := ⟨hcS, Metric.mem_ball_self (by positivity)⟩
  have hcD : (c, c) ∈ D :=
    ⟨(c, 0), hcT, (hAF (hTA hcT)).trans (framedExponential_zero g hEnorm q c)⟩
  have hDB : D ⊆ B.dom ∩ V₀ := by
    rintro z ⟨x, hx, rfl⟩
    refine ⟨(A.map_source (hTA hx)).1, ?_⟩
    rw [hAF (hTA hx)]
    exact (hTQ hx).2
  have hBinv : MapsTo B.inv D (TotalSpace.proj ⁻¹' U) := by
    rintro z ⟨x, hx, rfl⟩
    exact (A.map_source (hTA hx)).2
  have hR : ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E)) ∞ R D :=
    (originalFrameForward_contMDiffOn g q hq).comp
      (B.inv_contMDiffOn.mono (fun z hz => (hDB hz).1)) hBinv
  have hleft : LeftInvOn R F T := by
    intro z hz
    change A.symm (F z) = z
    rw [← hAF (hTA hz)]
    exact A.left_inv (hTA hz)
  have hRD : MapsTo R D T := by
    rintro z ⟨x, hx, rfl⟩
    change A.symm (A x) ∈ T
    rw [A.left_inv (hTA hx)]
    exact hx
  have hright : RightInvOn R F D := by
    rintro z ⟨x, hx, rfl⟩
    change F (A.symm (A x)) = A x
    rw [A.left_inv (hTA hx)]
    exact (hAF (hTA hx)).symm
  refine ⟨S, hS, hcS, hSU, r, hr, D, hDopen, hcD, hDB,
    (fun z hz => (hclosed hz).1.2),
    (fun z hz => (hclosed hz).1.1.2),
    (fun z hz => (hclosed hz).2), ?_, hF.mono hTU, hR, ?_, hRD, hleft, hright⟩
  · exact image_congr (fun z hz => hAF (hTA hz))
  · intro z hz
    change F z ∈ D
    rw [← hAF (hTA hz)]
    exact mem_image_of_mem A hz

#check @exists_open_closedBall_product
#print axioms exists_open_closedBall_product
#check @framedExponential
#print axioms framedExponential
#check @framedBranchInverse
#print axioms framedBranchInverse
#check @framedExponential_contMDiffOn
#print axioms framedExponential_contMDiffOn
#check @framedExponential_zero
#print axioms framedExponential_zero
#check @framedBranchInverse_fst
#print axioms framedBranchInverse_fst
#check @originalFramedBranch_exists
#print axioms originalFramedBranch_exists

end IndexTheory.SpinCIndex.ProFramedBranchConsumer
