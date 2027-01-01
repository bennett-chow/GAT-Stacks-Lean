/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyYoung

/-! # Spacetime derivatives of the real entropy tensor -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem
local notation "Met" => SmoothRiemannianMetric II M
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

/-- Fixed smooth sections probe the moving tensor and its
covariant derivative. The potential need not solve a PDE. -/
def nativeEntropyJetsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ U : Set ℝ, IsOpen U → U ⊆ D.regular →
    ∀ (v : ℝ → Sc) (T : ℝ),
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ) →
    let g := S.family.metric
    let B := fun t => nativeEntropyForm (g t) (v t) (T - t)
    ∀ X Y Z : Vec,
      ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => B p.1 p.2 (Y p.2) (Z p.2))
        (U ×ˢ univ) ∧
      ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
        nablaBilinear (g p.1) (B p.1) p.2 (X p.2) (Y p.2) (Z p.2)) (U ×ˢ univ)

open DifferentialGeometry.Tensor.Coordinates
open private inverse_at spatial_derivative from
  RicciFlow.Geometry.Flow.RicciFlow.NativeProjectedSmooth
open private nablaBilinear_eval_sections from RicciFlow.Geometry.Operator.KahlerDirichletHessian
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace
private local instance : IsManifold II 1 M := IsManifold.of_le (n := ∞) (by decide)
variable {D : RealTimeInterval}
variable {U : Set ℝ}

omit [SigmaCompactSpace M] in
private lemma metric_entry (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (hu : U ⊆ D.regular) (X Y : Vec) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      (S.family.metric p.1).inner p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
  intro p hp
  exact (hS.smoothMetric.pairSmoothAt (D.regular_isOpen.mem_nhds (hu hp.1))
    ![X, Y]).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma ricci_entry (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (X Y : Vec) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      ricciBilinear (S.family.metric p.1) p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
  have hd : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      deriv (fun s => (S.family.metric s).inner p.2 (X p.2) (Y p.2)) p.1) (U ×ˢ univ) := by
    intro p hp
    exact (timeDeriv_smoothAt (((metric_entry S hS hu X Y) p hp).contMDiffAt
      ((ho.prod isOpen_univ).mem_nhds hp)) (by simp)).contMDiffWithinAt
  refine (contMDiffOn_const (c := (-1 / 2 : ℝ)) |>.mul hd).congr ?_
  rintro ⟨t, x⟩ ht
  have he : HasDerivAt (fun s => (S.family.metric s).inner x (X x) (Y x))
      (-2 * ricciTensor (S.family.metric t) x (X x) (Y x)) t := by
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using
      metricDerivAt S hS ⟨t, hu ht.1⟩ x (X x) (Y x)
  change ricciTensor (S.family.metric t) x (X x) (Y x) = _
  simp only [Pi.mul_apply, he.deriv]
  ring

omit [SigmaCompactSpace M] in
private lemma connection_entry (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (X Y Z : Vec) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      (S.family.metric p.1).inner p.2 (LeviCivita (S.family.metric p.1) Y p.2 (X p.2))
        (Z p.2)) (U ×ˢ univ) := by
  let br := fun A B : Vec => (⟨VectorField.mlieBracket II A B,
    mlieBracket_contMDiff A.contMDiff B.contMDiff⟩ : Vec)
  have dg (A B C : Vec) := spatial_derivative ho (metric_entry S hS hu B C) A.contMDiff
  have m := metric_entry S hS hu
  have h := (((((dg X Y Z).add (dg Y Z X)).sub (dg Z X Y)).sub
    (m X (br Y Z))).add (m Y (br Z X))).add (m Z (br X Y))
  refine (contMDiffOn_const (c := (1 / 2 : ℝ)) |>.mul h).congr ?_
  rintro ⟨t, x⟩ _
  exact leviCivitaConnectionOfMetric_inner_eq_koszulScalar (S.family.metric t) X Y Z x
    (X.contMDiff.mdifferentiable (by simp) x) (Y.contMDiff.mdifferentiable (by simp) x)
    (Z.contMDiff.mdifferentiable (by simp) x)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma eval_chart (g : Met) (z x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace II) z).baseSet)
    (L : TangentSpace II x →ₗ[ℝ] ℝ) (W : TangentSpace II x) :
    let e := fun i => chartBasisVecFiber (I := II) z i x
    L W = ∑ i, (∑ j, chartInvGramMatrix g z x i j * g.inner x W (e j)) * L (e i) := by
  intro e
  let b := chartBasisFamily (I := II) z hx
  conv_lhs => rw [← b.sum_repr W]
  simp only [map_sum, map_smul, smul_eq_mul, b,
    basis_repr_eq_sum_inv_inner g x _ _ (chartInvGram_inverse g z hx), chartBasisFamily_apply, e]

omit [SigmaCompactSpace M] in
private lemma evaluate_slot (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular)
    (L : ℝ → ∀ x : M, TangentSpace II x →ₗ[ℝ] ℝ)
    (W : ℝ → ∀ x : M, TangentSpace II x)
    (hl : ∀ Z : Vec, ContMDiffOn PP 𝓘(ℝ) ∞
      (fun p : ℝ × M => L p.1 p.2 (Z p.2)) (U ×ˢ univ))
    (hw : ∀ Z : Vec, ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      (S.family.metric p.1).inner p.2 (W p.1 p.2) (Z p.2)) (U ×ˢ univ)) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => L p.1 p.2 (W p.1 p.2)) (U ×ˢ univ) := by
  rintro ⟨t, z⟩ hp
  obtain ⟨X, hX, he⟩ := exists_smooth_chartBasisExtension (I := II) z
  let e := fun i => (⟨X i, hX i⟩ : Vec)
  let g := S.family.metric
  let Q := fun p : ℝ × M => ∑ i, (∑ j, chartInvGramMatrix (g p.1) z p.2 i j *
    (g p.1).inner p.2 (W p.1 p.2) (X j p.2)) * L p.1 p.2 (X i p.2)
  have hn := (ho.prod (isOpen_univ (X := M))).mem_nhds hp
  have hq : ContMDiffAt PP 𝓘(ℝ) ∞ Q (t, z) := by
    apply ContMDiffAt.sum
    intro i _
    refine ContMDiffAt.mul ?_ ((hl (e i) _ hp).contMDiffAt hn)
    apply ContMDiffAt.sum
    intro j _
    exact (inverse_at S hS z i j (hu hp.1)).mul ((hw (e j) _ hp).contMDiffAt hn)
  refine (hq.congr_of_eventuallyEq ?_).contMDiffWithinAt
  let a := trivializationAt E (TangentSpace II) z
  have hz : z ∈ a.baseSet := mem_baseSet_trivializationAt E (TangentSpace II) z
  filter_upwards [(continuous_snd.tendsto (t, z)).eventually (a.open_baseSet.mem_nhds hz),
    (continuous_snd.tendsto (t, z)).eventually he] with p h h'
  simp only [Q, h']
  exact eval_chart (g p.1) z p.2 h _ _

omit [SigmaCompactSpace M] in
private lemma moving_hessian (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular) (v : ℝ → Sc)
    (hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    (X Y : Vec) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      hessFun (S.family.metric p.1) (v p.1) p.2 (X p.2) (Y p.2)) (U ×ˢ univ) := by
  have hd := spatial_derivative ho (spatial_derivative ho hv Y.contMDiff) X.contMDiff
  have hc := evaluate_slot S hS ho hu
    (fun t x => (mvfderiv II (v t) x).toLinearMap)
    (fun t x => LeviCivita (S.family.metric t) Y x (X x))
    (fun Z => spatial_derivative ho hv Z.contMDiff) (connection_entry S hS ho hu X Y)
  refine (hd.sub hc).congr ?_
  rintro ⟨t, x⟩ _
  have hθ := (cotangentCov_mvfderiv_smooth (I := II) (v t).contMDiff x).mdifferentiableAt
    (by simp)
  have h := cotangentCov_dualPairing (LeviCivita (S.family.metric t)) hθ
    (Y.contMDiff.mdifferentiable (by simp) x) (X x)
  rw [hessFun_eq_abstract _ (v t).contMDiff]
  exact eq_sub_of_add_eq h.symm

omit [SigmaCompactSpace M] in
private lemma entropy_entry (S : SolutionOn (I := II) (M := M) D)
    (hS : IsSolutionOn S) (ho : IsOpen U) (hu : U ⊆ D.regular) (v : ℝ → Sc) (T : ℝ)
    (hv : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => v p.1 p.2) (U ×ˢ univ))
    (Y Z : Vec) :
    ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M =>
      nativeEntropyForm (S.family.metric p.1) (v p.1) (T - p.1) p.2 (Y p.2) (Z p.2))
      (U ×ˢ univ) := by
  have hq : ContMDiffOn PP 𝓘(ℝ) ∞ (fun p : ℝ × M => T - p.1) (U ×ˢ univ) :=
    contMDiffOn_const.sub contMDiff_fst.contMDiffOn
  exact ((moving_hessian S hS ho hu v hv Y Z).sub
    (hq.mul (ricci_entry S hS ho hu Y Z))).add
      ((contMDiffOn_const (c := (1 / 2 : ℝ))).mul (metric_entry S hS hu Y Z))

omit [SigmaCompactSpace M] in
/-- Evaluate the covariant derivative on three fixed sections.
The moving connection acts on each of the two tensor slots. -/
theorem native_entropy_jets (S : SolutionOn (I := II) (M := M) D) :
    nativeEntropyJetsContract S := by
  intro hS U ho hu v T hv g B X Y Z
  have hb := entropy_entry S hS ho hu v T hv
  refine ⟨hb Y Z, ?_⟩
  have hd := spatial_derivative ho (hb Y Z) X.contMDiff
  have hy := evaluate_slot S hS ho hu (fun t x => (B t x).flip (Z x))
    (fun t x => LeviCivita (g t) Y x (X x)) (fun W => hb W Z) (connection_entry S hS ho hu X Y)
  have hz := evaluate_slot S hS ho hu (fun t x => B t x (Y x))
    (fun t x => LeviCivita (g t) Z x (X x)) (hb Y) (connection_entry S hS ho hu X Z)
  refine ((hd.sub hy).sub hz).congr ?_
  rintro ⟨t, x⟩ _
  obtain ⟨A, hA⟩ := (native_entropy_flux (g t) (v t) (T - t)).2.2.1
  exact nablaBilinear_eval_sections (g t) (B t) A hA Y Z x (X x)

end DifferentialGeometry.PDE.RicciFlow
end
