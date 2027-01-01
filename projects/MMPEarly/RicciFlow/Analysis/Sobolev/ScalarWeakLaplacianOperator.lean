/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import RicciFlow.Analysis.Sobolev.ScalarVariationalResolvent
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The native positive scalar weak-Laplacian operator

The original H¹ weak graph determines a partial operator on physical scalar L².
Its sign is −Δ, with no classical maximal-domain or smooth-core assertion.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "L₂" => Lp ℝ 2 (riemannianVolumeMeasure I M g)

/-- The literal image of the original weak graph under `(a,f) ↦ (Ja,-f)`. -/
def scalarPositiveWeakLaplacianGraph : Submodule ℝ (L₂ × L₂) :=
  (scalarWeakLaplacianGraph g).map
    ((scalarH1ToL2 g).toLinearMap.prodMap (-LinearMap.id : L₂ →ₗ[ℝ] L₂))

/-- The positive scalar operator is the canonical partial map of this graph. -/
def scalarWeakLaplacianOperator : L₂ →ₗ.[ℝ] L₂ :=
  (scalarPositiveWeakLaplacianGraph g).toLinearPMap

/-- Membership uses exactly the original native H¹/physical weak equation. -/
theorem mem_scalarPositiveWeakLaplacianGraph_iff (u v : L₂) :
    (u, v) ∈ scalarPositiveWeakLaplacianGraph g ↔
      ∃ a : TensorH1Compl g 0 0, scalarH1ToL2 g a = u ∧ HasScalarWeakLaplacian g a (-v) := by
  rw [scalarPositiveWeakLaplacianGraph, Submodule.mem_map]
  constructor
  · rintro ⟨⟨a, f⟩, hf, he⟩
    change (scalarH1ToL2 g a, -f) = (u, v) at he
    obtain ⟨ha, hv⟩ := Prod.mk.inj he
    refine ⟨a, ha, ?_⟩
    have hv' : f = -v := by rw [← hv, neg_neg]
    rw [← hv']
    exact hf
  · rintro ⟨a, ha, hf⟩
    refine ⟨(a, -v), hf, ?_⟩
    change (scalarH1ToL2 g a, -(-v)) = (u, v)
    rw [ha, neg_neg]

/-- Functionality excludes the junk branch of `Submodule.toLinearPMap`. -/
theorem scalarPositiveWeakLaplacianGraph_fst_zero (p : L₂ × L₂)
    (hp : p ∈ scalarPositiveWeakLaplacianGraph g) (hz : p.1 = 0) : p.2 = 0 := by
  obtain ⟨a, ha, hf⟩ := (mem_scalarPositiveWeakLaplacianGraph_iff g p.1 p.2).mp hp
  have hzero : a = 0 := scalarH1ToL2_injective g (by simpa only [map_zero] using ha.trans hz)
  rw [hzero] at hf
  exact neg_eq_zero.mp (hasScalarWeakLaplacian_unique g 0 (-p.2) 0 hf
    (hasScalarWeakLaplacian_zero g))

/-- The actual partial operator has precisely the original positive weak graph. -/
theorem scalarWeakLaplacianOperator_graph :
    (scalarWeakLaplacianOperator g).graph = scalarPositiveWeakLaplacianGraph g :=
  Submodule.toLinearPMap_graph_eq _ (scalarPositiveWeakLaplacianGraph_fst_zero g)

/-- The operator graph is equivalent to the original native weak equation. -/
theorem mem_scalarWeakLaplacianOperator_graph_iff (u v : L₂) :
    (u, v) ∈ (scalarWeakLaplacianOperator g).graph ↔
      ∃ a : TensorH1Compl g 0 0, scalarH1ToL2 g a = u ∧ HasScalarWeakLaplacian g a (-v) := by
  rw [scalarWeakLaplacianOperator_graph]
  exact mem_scalarPositiveWeakLaplacianGraph_iff g u v

/-- The domain consists exactly of physical realizations of native weak-graph inputs. -/
theorem mem_scalarWeakLaplacianOperator_domain_iff (u : L₂) :
    u ∈ (scalarWeakLaplacianOperator g).domain ↔
      ∃ a : TensorH1Compl g 0 0, scalarH1ToL2 g a = u ∧
        ∃ f : L₂, HasScalarWeakLaplacian g a f := by
  constructor
  · intro hu
    obtain ⟨a, ha, hf⟩ := (mem_scalarWeakLaplacianOperator_graph_iff g u
      (scalarWeakLaplacianOperator g ⟨u, hu⟩)).mp
        ((scalarWeakLaplacianOperator g).mem_graph ⟨u, hu⟩)
    exact ⟨a, ha, _, hf⟩
  · rintro ⟨a, ha, f, hf⟩
    have hg : (u, -f) ∈ (scalarWeakLaplacianOperator g).graph :=
      (mem_scalarWeakLaplacianOperator_graph_iff g u (-f)).mpr ⟨a, ha, by simpa using hf⟩
    exact LinearPMap.mem_domain_of_mem_graph hg

/-- Every native preimage satisfies the original equation with the negative operator value. -/
theorem hasScalarWeakLaplacian_neg_operator_apply
    (u : (scalarWeakLaplacianOperator g).domain) (a : TensorH1Compl g 0 0)
    (ha : scalarH1ToL2 g a = (u : L₂)) :
    HasScalarWeakLaplacian g a (-(scalarWeakLaplacianOperator g u)) := by
  obtain ⟨b, hb, hf⟩ := (mem_scalarWeakLaplacianOperator_graph_iff g (u : L₂)
    (scalarWeakLaplacianOperator g u)).mp ((scalarWeakLaplacianOperator g).mem_graph u)
  have hab : a = b := scalarH1ToL2_injective g (ha.trans hb.symm)
  exact hab.symm ▸ hf

/-- The positive operator pairing is exactly the original native minimal energy. -/
theorem scalarWeakLaplacianOperator_energy
    (u : (scalarWeakLaplacianOperator g).domain) (a b : TensorH1Compl g 0 0)
    (ha : scalarH1ToL2 g a = (u : L₂)) :
    scalarMinimalEnergy g a b = ⟪scalarWeakLaplacianOperator g u, scalarH1ToL2 g b⟫_ℝ := by
  simpa only [inner_neg_left, neg_neg] using
    (hasScalarWeakLaplacian_iff_energy g a _).mp
      (hasScalarWeakLaplacian_neg_operator_apply g u a ha) b

/-- Physical Green integrability and the positive signed identity hold for every native test. -/
theorem scalarWeakLaplacianOperator_green
    (u : (scalarWeakLaplacianOperator g).domain) (a b : TensorH1Compl g 0 0)
    (ha : scalarH1ToL2 g a = (u : L₂)) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => scalarWeakLaplacianOperator g u x * scalarH1ToL2 g b x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g) =
      ∫ x, scalarWeakLaplacianOperator g u x * scalarH1ToL2 g b x
        ∂riemannianVolumeMeasure I M g := by
  refine ⟨(scalarMinimalEnergy_eq_integral_globalGradient g a b).1,
    (Lp.memLp (scalarWeakLaplacianOperator g u)).integrable_mul (Lp.memLp (scalarH1ToL2 g b)), ?_⟩
  rw [← (scalarMinimalEnergy_eq_integral_globalGradient g a b).2,
    scalarWeakLaplacianOperator_energy g u a b ha, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm _ _

/-- The named variational producer satisfies the original differential weak equation. -/
theorem scalarVariationalSolution_hasScalarWeakLaplacian (r : ℝ) (hr : 0 < r) (f : L₂) :
    HasScalarWeakLaplacian g (scalarVariationalSolution g r hr f)
      (r • scalarResolvent g r hr f - f) :=
  (variational_eq_iff_hasScalarWeakLaplacian g r f _).mp
    (scalarVariationalSolution_spec g r hr f)

/-- The actual positive-rate resolvent lies in the native operator domain. -/
theorem scalarResolvent_mem_scalarWeakLaplacianOperator_domain (r : ℝ) (hr : 0 < r) (f : L₂) :
    scalarResolvent g r hr f ∈ (scalarWeakLaplacianOperator g).domain :=
  (mem_scalarWeakLaplacianOperator_domain_iff g _).mpr
    ⟨scalarVariationalSolution g r hr f, rfl, _,
      scalarVariationalSolution_hasScalarWeakLaplacian g r hr f⟩

/-- Applying the positive operator to its actual resolvent gives the literal forcing residual. -/
theorem scalarWeakLaplacianOperator_resolvent (r : ℝ) (hr : 0 < r) (f : L₂) :
    scalarWeakLaplacianOperator g
      ⟨scalarResolvent g r hr f, scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr f⟩ =
      f - r • scalarResolvent g r hr f := by
  apply (scalarWeakLaplacianOperator g).mem_graph_snd_inj
    ((scalarWeakLaplacianOperator g).mem_graph _) _ rfl
  apply (mem_scalarWeakLaplacianOperator_graph_iff g _ _).mpr
  refine ⟨scalarVariationalSolution g r hr f, rfl, ?_⟩
  simpa only [neg_sub] using scalarVariationalSolution_hasScalarWeakLaplacian g r hr f

/-- The right inverse identity uses the actual native operator and the named resolvent. -/
theorem scalarWeakLaplacianOperator_resolvent_inverse (r : ℝ) (hr : 0 < r) (f : L₂) :
    scalarWeakLaplacianOperator g
      ⟨scalarResolvent g r hr f, scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr f⟩ +
      r • scalarResolvent g r hr f = f := by
  rw [scalarWeakLaplacianOperator_resolvent, sub_add_cancel]

/-- The actual H¹ solution recovers the original native preimage of an operator-domain element. -/
theorem scalarVariationalSolution_operator (r : ℝ) (hr : 0 < r)
    (u : (scalarWeakLaplacianOperator g).domain) (a : TensorH1Compl g 0 0)
    (ha : scalarH1ToL2 g a = (u : L₂)) :
    scalarVariationalSolution g r hr (scalarWeakLaplacianOperator g u + r • (u : L₂)) = a := by
  symm
  apply (scalarVariationalSolution_eq_iff g r hr _ a).mpr
  intro b
  rw [scalarWeakLaplacianOperator_energy g u a b ha, ha, inner_add_left, real_inner_smul_left]

/-- The left inverse identity holds on the actual native partial-operator domain. -/
theorem scalarResolvent_operator_inverse (r : ℝ) (hr : 0 < r)
    (u : (scalarWeakLaplacianOperator g).domain) :
    scalarResolvent g r hr (scalarWeakLaplacianOperator g u + r • (u : L₂)) = (u : L₂) := by
  obtain ⟨a, ha, _⟩ := (mem_scalarWeakLaplacianOperator_domain_iff g (u : L₂)).mp u.property
  change scalarH1ToL2 g
    (scalarVariationalSolution g r hr (scalarWeakLaplacianOperator g u + r • (u : L₂))) = _
  rw [scalarVariationalSolution_operator g r hr u a ha, ha]

/-- The domain equals the range of the actual resolvent at every positive rate. -/
theorem scalarWeakLaplacianOperator_domain_eq_range_resolvent (r : ℝ) (hr : 0 < r) :
    (scalarWeakLaplacianOperator g).domain = (scalarResolvent g r hr).range := by
  ext u
  constructor
  · intro hu
    exact ⟨scalarWeakLaplacianOperator g ⟨u, hu⟩ + r • u,
      scalarResolvent_operator_inverse g r hr ⟨u, hu⟩⟩
  · rintro ⟨f, rfl⟩
    exact scalarResolvent_mem_scalarWeakLaplacianOperator_domain g r hr f

/-- Actual resolvent density gives density of the unbounded operator domain. -/
theorem scalarWeakLaplacianOperator_dense_domain :
    Dense ((scalarWeakLaplacianOperator g).domain : Set L₂) := by
  rw [scalarWeakLaplacianOperator_domain_eq_range_resolvent g 1 zero_lt_one]
  exact scalarResolvent_denseRange g 1 zero_lt_one

/-- The native positive operator is symmetric for the actual scalar L² inner product. -/
theorem scalarWeakLaplacianOperator_symm
    (u v : (scalarWeakLaplacianOperator g).domain) :
    ⟪scalarWeakLaplacianOperator g u, (v : L₂)⟫_ℝ =
      ⟪(u : L₂), scalarWeakLaplacianOperator g v⟫_ℝ := by
  obtain ⟨a, ha, _⟩ := (mem_scalarWeakLaplacianOperator_domain_iff g (u : L₂)).mp u.property
  obtain ⟨b, hb, _⟩ := (mem_scalarWeakLaplacianOperator_domain_iff g (v : L₂)).mp v.property
  have hs := hasScalarWeakLaplacian_symm g a b _ _
    (hasScalarWeakLaplacian_neg_operator_apply g u a ha)
    (hasScalarWeakLaplacian_neg_operator_apply g v b hb)
  simpa only [ha, hb, inner_neg_left, inner_neg_right, neg_inj] using hs

/-- Its self-pairing is nonnegative, by the original native minimal energy. -/
theorem scalarWeakLaplacianOperator_nonneg
    (u : (scalarWeakLaplacianOperator g).domain) :
    0 ≤ ⟪scalarWeakLaplacianOperator g u, (u : L₂)⟫_ℝ := by
  obtain ⟨a, ha, _⟩ := (mem_scalarWeakLaplacianOperator_domain_iff g (u : L₂)).mp u.property
  rw [← ha, ← scalarWeakLaplacianOperator_energy g u a a ha]
  exact scalarMinimalEnergy_nonneg g a

/-- The actual densely defined unbounded operator equals its native adjoint.
Surjectivity of `A + 1` identifies each adjoint-domain element with an actual
resolvent output; no bounded-adjoint shortcut or maximal-domain assumption is used. -/
theorem scalarWeakLaplacianOperator_isSelfAdjoint :
    IsSelfAdjoint (scalarWeakLaplacianOperator g) := by
  let A := scalarWeakLaplacianOperator g
  have hd : Dense (A.domain : Set L₂) := scalarWeakLaplacianOperator_dense_domain g
  have hs : A.IsFormalAdjoint A := scalarWeakLaplacianOperator_symm g
  have hle : A ≤ A.adjoint := hs.le_adjoint hd
  apply LinearPMap.isSelfAdjoint_def.mpr
  symm
  apply LinearPMap.eq_of_le_of_domain_eq hle
  apply le_antisymm hle.1
  intro y hy
  let ya : A.adjoint.domain := ⟨y, hy⟩
  let z : A.domain := ⟨scalarResolvent g 1 zero_lt_one (A.adjoint ya + y),
    scalarResolvent_mem_scalarWeakLaplacianOperator_domain g 1 zero_lt_one _⟩
  have hz : A z + (z : L₂) = A.adjoint ya + y := by
    simpa only [one_smul] using
      scalarWeakLaplacianOperator_resolvent_inverse g 1 zero_lt_one (A.adjoint ya + y)
  have he : y = (z : L₂) := by
    apply ext_inner_right ℝ
    intro f
    let v : A.domain := ⟨scalarResolvent g 1 zero_lt_one f,
      scalarResolvent_mem_scalarWeakLaplacianOperator_domain g 1 zero_lt_one f⟩
    have hv : A v + (v : L₂) = f := by
      simpa only [one_smul] using scalarWeakLaplacianOperator_resolvent_inverse g 1 zero_lt_one f
    have hya := LinearPMap.adjoint_isFormalAdjoint hd ya v
    have hza := hs z v
    have hzv := congrArg (fun w : L₂ => ⟪w, (v : L₂)⟫_ℝ) hz
    simp only [inner_add_left] at hzv
    change ⟪A.adjoint ya, (v : L₂)⟫_ℝ = ⟪y, A v⟫_ℝ at hya
    rw [← hv, inner_add_right, inner_add_right, ← hya, ← hza]
    exact hzv.symm
  exact he ▸ z.property

/-- Self-adjointness gives closedness of the actual L² × L² graph. -/
theorem scalarWeakLaplacianOperator_isClosed : (scalarWeakLaplacianOperator g).IsClosed :=
  (scalarWeakLaplacianOperator_isSelfAdjoint g).isClosed

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
