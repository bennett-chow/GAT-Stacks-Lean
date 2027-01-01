/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeMovingDifferential
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisBracket
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.ManifoldSmoothness

/-! # Smoothness of the projected Hessian norm along a Kähler family -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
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
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace


/-- The norm of the actual Hermitian Hessian is jointly smooth on the open slab. -/
def nativeProjectedSmoothContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S →
  ∀ (f : ℝ → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (U : Set ℝ), IsOpen U → U ⊆ D.regular →
    let g := S.family.metric
    let J := fun x : M => (ComplexManifold.canonicalRealTangentJ x).toLinearMap
    (∀ t ∈ U, IsKahler (g t)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => rowHermitianSquare (g p.1) (f p.1) p.2 (J p.2))
      (U ×ˢ (univ : Set M))

open DifferentialGeometry.Geometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open private pair_smooth_at from RicciFlow.Geometry.Flow.RicciFlow.NativeMovingDifferential
open private frame_orthonormal from RicciFlow.Geometry.Operator.KahlerDirichletHessian

local notation "I₀" => 𝓘(ℝ, E)
local notation "P₀" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E] in
private lemma spatial_derivative {U : Set ℝ} (ho : IsOpen U) {f : ℝ × M → ℝ}
    (hf : ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞ f (U ×ˢ (univ : Set M)))
    {X : ∀ x : M, TangentSpace I₀ x}
    (hx : ContMDiff I₀ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X)) :
    ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => mvfderiv I₀ (fun y => f (p.1, y)) p.2 (X p.2))
      (U ×ˢ (univ : Set M)) := by
  intro p hp
  exact (pair_smooth_at (Y := fun _ => X)
    ((hf p hp).contMDiffAt ((ho.prod isOpen_univ).mem_nhds hp))
    (hx.comp contMDiff_snd p)).contMDiffWithinAt

omit [SigmaCompactSpace M] in
private lemma fixed_hessian (g : SmoothRiemannianMetric I₀ M)
    {U : Set ℝ} (ho : IsOpen U) (f : ℝ → C^∞⟮I₀, M; ℝ⟯)
    (hf : ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M)))
    {X Y : ∀ x : M, TangentSpace I₀ x}
    (hx : ContMDiff I₀ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hy : ContMDiff I₀ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hessFun g (f p.1) p.2 (X p.2) (Y p.2))
      (U ×ˢ (univ : Set M)) := by
  have hd := spatial_derivative ho (spatial_derivative ho hf hy) hx
  have hc := spatial_derivative ho hf (covApply_contMDiff (LeviCivita g) hx hy)
  refine (hd.sub hc).congr ?_
  rintro ⟨t, x⟩ _
  have hθ := (cotangentCov_mvfderiv_smooth (I := I₀) (f t).contMDiff x).mdifferentiableAt
    (by simp)
  have h := cotangentCov_dualPairing (LeviCivita g) hθ
    ((hy x).mdifferentiableAt (by simp)) (X x)
  rw [hessFun_eq_abstract g (f t).contMDiff]
  exact (eq_sub_of_add_eq h.symm)

omit [SigmaCompactSpace M] in
private lemma fixed_projected (g : SmoothRiemannianMetric I₀ M)
    {U : Set ℝ} (ho : IsOpen U) (f : ℝ → C^∞⟮I₀, M; ℝ⟯)
    (hf : ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M)))
    {X Y : ∀ x : M, TangentSpace I₀ x}
    (hx : ContMDiff I₀ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% X))
    (hy : ContMDiff I₀ (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hermitianHessian g (f p.1) p.2 (X p.2) (Y p.2))
      (U ×ˢ (univ : Set M)) := by
  have hJ := (ComplexManifold.canonicalRealTangentJ (E := E) (M := M)).contMDiff_toFun
  simp only [hermitianHessian_apply]
  exact ((fixed_hessian g ho f hf hx hy).add (fixed_hessian g ho f hf
    (hJ.clm_bundle_apply hx) (hJ.clm_bundle_apply hy))).div_const 2

omit [SigmaCompactSpace M] in
private lemma chart_entry (g : ℝ → SmoothRiemannianMetric I₀ M)
    {U : Set ℝ} (ho : IsOpen U) (hg : ∀ t ∈ U, IsKahler (g t))
    (f : ℝ → C^∞⟮I₀, M; ℝ⟯)
    (hf : ContMDiffOn P₀ 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (U ×ˢ (univ : Set M)))
    (z : M) (i j : Fin (Module.finrank ℝ E)) {t : ℝ} (ht : t ∈ U) :
    ContMDiffAt P₀ 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M =>
      hermitianHessian (g p.1) (f p.1) p.2 (chartBasisVecFiber (I := I₀) z i p.2)
        (chartBasisVecFiber (I := I₀) z j p.2)) (t, z) := by
  obtain ⟨X, hX, he⟩ := exists_smooth_chartBasisExtension (I := I₀) z
  have hu : U ×ˢ (univ : Set M) ∈ 𝓝 (t, z) := (ho.prod isOpen_univ).mem_nhds ⟨ht, mem_univ z⟩
  refine ((fixed_projected (g t) ho f hf (hX i) (hX j)) _ ⟨ht, mem_univ z⟩).contMDiffAt
    hu |>.congr_of_eventuallyEq ?_
  filter_upwards [hu, (continuous_snd.tendsto (t, z)).eventually he] with p hp h
  rw [h i, h j, ← twistedTensor_dc (g t) (hg t ht),
    ← twistedTensor_dc (g p.1) (hg p.1 hp.1)]

omit [SigmaCompactSpace M] in
private lemma projected_entry (g : SmoothRiemannianMetric I₀ M) (hg : IsKahler g)
    (v : C^∞⟮I₀, M; ℝ⟯) (x : M) (Y Z : TangentSpace I₀ x) :
    twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
      x (vec2 Y Z) = hermitianHessian g v x Y Z := by
  rw [show vec2 Y Z = ![Y, Z] from by ext i; fin_cases i <;> rfl]
  exact twistedTensor_dc g hg v x Y Z

omit [SigmaCompactSpace M] in
private lemma projected_inner (g : SmoothRiemannianMetric I₀ M)
    (hg : IsKahler g) (v : C^∞⟮I₀, M; ℝ⟯) (x : M) :
    let A := twistedTensor (DifferentialForm.exteriorDerivative (ComplexManifold.canonicalDC v))
    tensorSq g (hermitianHessian g v) x = inner02 g x (A x) (A x) := by
  intro A
  let e := smoothOrthoFrameBasis g x
  have hinv := metricInverseInBasis_of_orthonormal g e (frame_orthonormal g x)
  rw [inner02_eq_coord_direct g x e _ hinv]
  unfold tensorSq tensorPair
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro k _ hk
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hk])]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
    intro l _ hl
    simp [identityInvMetric, diagonalInvMetric, Ne.symm hl])]
  simp only [identityInvMetric, diagonalInvMetric, ite_true, one_mul, A, projected_entry g hg]
  rfl

omit [SigmaCompactSpace M] in
private lemma projected_chart (g : SmoothRiemannianMetric I₀ M)
    (hg : IsKahler g) (v : C^∞⟮I₀, M; ℝ⟯) (z x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I₀) z).baseSet) :
    let w := fun i => chartBasisVecFiber (I := I₀) z i x
    let A := fun i j => hermitianHessian g v x (w i) (w j)
    let G := chartInvGramMatrix g z x
    tensorSq g (hermitianHessian g v) x =
      ∑ i, ∑ j, ∑ k, ∑ l, G i k * G j l * A i j * A k l := by
  intro w A G
  rw [projected_inner g hg v x,
    inner02_eq_coord_direct g x (chartBasisFamily (I := I₀) z hx) _ (chartInvGram_inverse g z hx)]
  simp only [chartBasisFamily_apply, projected_entry g hg, w, A, G]

omit [SigmaCompactSpace M] in
private lemma inverse_at {D : RealTimeInterval} (S : SolutionOn (I := I₀) (M := M) D)
    (hS : IsSolutionOn S) (z : M) (i j : Fin (Module.finrank ℝ E))
    {t : ℝ} (ht : t ∈ D.regular) :
    ContMDiffAt P₀ 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => chartInvGramMatrix (S.family.metric p.1) z p.2 i j) (t, z) := by
  have h := MetricFamilySmoothOn.chartInvGramMatrix_jointContMDiffOn
    S.family.metric hS.smoothMetric z i j
  have hp : (z, t) ∈ (chartAt E z).source ×ˢ D.regular := ⟨mem_chart_source _ _, ht⟩
  exact ((h _ hp).contMDiffAt (((chartAt E z).open_source.prod D.regular_isOpen).mem_nhds hp)).comp
    (t, z) (contMDiffAt_snd.prodMk contMDiffAt_fst)

/-- Compute the projected components using the fixed metric at the central clock.
Only the contraction uses inverse Gram matrices at the varying clocks. -/
theorem native_projected_smooth {D : RealTimeInterval}
    (S : SolutionOn (I := I₀) (M := M) D) : nativeProjectedSmoothContract S := by
  intro hS f U ho hr g J hg hf
  rintro ⟨t, z⟩ ⟨ht, _⟩
  let A := fun (p : ℝ × M) i j =>
    hermitianHessian (g p.1) (f p.1) p.2 (chartBasisVecFiber (I := I₀) z i p.2)
      (chartBasisVecFiber (I := I₀) z j p.2)
  let G := fun p : ℝ × M => chartInvGramMatrix (g p.1) z p.2
  let Q := fun p : ℝ × M => ∑ i, ∑ j, ∑ k, ∑ l, G p i k * G p j l * A p i j * A p k l
  have hQ : ContMDiffAt P₀ 𝓘(ℝ, ℝ) ∞ Q (t, z) := by
    apply ContMDiffAt.sum
    intro i _
    apply ContMDiffAt.sum
    intro j _
    apply ContMDiffAt.sum
    intro k _
    apply ContMDiffAt.sum
    intro l _
    exact (((inverse_at S hS z i k (hr ht)).mul (inverse_at S hS z j l (hr ht))).mul
      (chart_entry g ho hg f hf z i j ht)).mul (chart_entry g ho hg f hf z k l ht)
  refine (hQ.congr_of_eventuallyEq ?_).contMDiffWithinAt
  let e := trivializationAt E (TangentSpace I₀) z
  have hz : z ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I₀) z
  filter_upwards [(continuous_snd.tendsto (t, z)).eventually (e.open_baseSet.mem_nhds hz),
    (continuous_fst.tendsto (t, z)).eventually (ho.mem_nhds ht)] with p hp hu
  exact (native_dirichlet_action (g p.1) (hg _ hu) (f p.1) p.2).1.trans
    (projected_chart (g p.1) (hg _ hu) (f p.1) z p.2 hp)

end DifferentialGeometry.PDE.RicciFlow
end
