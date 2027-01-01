import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Geometry.OddSignatureOperatorSymmetry3
import IndexTheory.Geometry.EtaEven3
import IndexTheory.Analysis.SmoothFormL2Pairing
import IndexTheory.Analysis.TwoFormCurvaturePotentialL2
import DifferentialGeometry.Geometry.Curvature.Sphere.ConstCurvature
import DifferentialGeometry.Geometry.Curvature.Components.RicciTrace
import DifferentialGeometry.Geometry.Curvature.MetricPairing
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative

/-!
# Kernel of the odd signature operator and the reduced eta invariant of the round sphere

Bochner vanishing on closed oriented three-manifolds: if the curvature potential of the
two-form Weitzenböck formula is bounded below by a positive constant, harmonic two-forms vanish.
On the round three-sphere the potential is exactly `2`, so `ker Δ₂ = 0`; on a connected manifold
closed functions are constant. Hence the kernel of the even-form odd signature operator on the
round sphere is spanned by the constant function, `kernelDimEven = 1`, and the reduced eta
invariant is `1/2`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Bochner vanishing for harmonic two-forms -/

section Bochner3
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [I.Boundaryless]

/-- **Bochner vanishing.** On a closed oriented Riemannian three-manifold whose two-form
curvature potential is bounded below by a positive constant in `L²`, every harmonic two-form
(`Δ₂ α = 0`) vanishes. -/
theorem metricHodgeLaplacian3Two_eq_zero_of_potential_ge
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) {c : ℝ} (hc : 0 < c)
    (hW : ∀ β : DifferentialForm I M 2,
      c * metricFormL2Inner g β β ≤
        metricFormL2Inner g (smoothTwoFormCurvaturePotential g β) β)
    (α : DifferentialForm I M 2) (hα : metricHodgeLaplacian3Two g o α = 0) : α = 0 := by
  have h := metricHodgeLaplacian3Two_tensorH1_pairing g o α
    ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2)
  have hj : TensorH1ComplToTensorL2 g 0 2
      ((⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2) : TensorH1Compl g 0 2) =
      (smoothFormToTensor g α : TensorL2 0 2 g) :=
    TensorH1ComplToTensorL2_smoothToTensorH1Compl_eq_coe g 0 2 ⟨smoothFormToTensor g α⟩
  rw [hj, tensorL2TwoFormCurvaturePotential_smoothFormToTensor, smoothFormToTensor_inner,
    smoothFormToTensor_inner, smoothFormToTensor_inner, hα, metricFormL2Inner_zero_left,
    real_inner_self_eq_norm_sq, UniformSpace.Completion.norm_coe] at h
  have hle := SmoothCcTensorH1.l2NormSq_le_h1NormSq
    (⟨smoothFormToTensor g α⟩ : SmoothCcTensorH1 g 0 2)
  have hL2 := smoothFormToTensor_inner g α α
  rw [real_inner_self_eq_norm_sq, UniformSpace.Completion.norm_coe] at hL2
  change ‖smoothFormToTensor g α‖ ^ 2 ≤ _ at hle
  have hWα := hW α
  have hnn := metricFormL2Inner_self_nonneg g α
  have h2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [h2] at h hL2
  have hF : metricFormL2Inner g α α ≤ 0 := by
    by_contra hneg
    linarith [mul_pos hc (lt_of_not_ge hneg)]
  exact (metricFormL2Inner_self_eq_zero g α).mp (le_antisymm hF hnn)

/-- Under a positive lower bound on the curvature potential, `ker Δ₂ = 0`. -/
theorem ker_metricHodgeLaplacian3Two_eq_bot_of_potential_ge
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) {c : ℝ} (hc : 0 < c)
    (hW : ∀ β : DifferentialForm I M 2,
      c * metricFormL2Inner g β β ≤
        metricFormL2Inner g (smoothTwoFormCurvaturePotential g β) β) :
    LinearMap.ker (metricHodgeLaplacian3Two g o) = ⊥ :=
  LinearMap.ker_eq_bot'.mpr fun α hα =>
    metricHodgeLaplacian3Two_eq_zero_of_potential_ge g o hc hW α hα

end Bochner3

/-! ### The curvature potential in an orthonormal frame -/

section PotentialFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem eta_ricci_kn_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ι → ι → ℝ) (a : ι → ι → ℝ)
    (ha : ∀ i j, a i j = -a j i) (i j : ι) :
    (1 / 2 : ℝ) * (∑ p, ∑ q,
      (S p i * (if q = j then 1 else 0) + S q j * (if p = i then 1 else 0) -
        S p j * (if q = i then 1 else 0) - S q i * (if p = j then 1 else 0)) * a p q) =
      ∑ p, S p i * a p j + ∑ p, S p j * a i p := by
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp_rw [ha j, ha i]
  simp only [mul_neg, Finset.sum_neg_distrib]
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
private theorem eta_two_form_skew {x : M} (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (u v : TangentSpace I x) : α ![u, v] = -α ![v, u] := by
  have h := α.map_swap (v := ![v, u]) (i := (0 : Fin 2)) (j := 1) (by decide)
  have hv : (![v, u] ∘ Equiv.swap 0 1) = ![u, v] := by
    funext a; fin_cases a <;> rfl
  rw [hv] at h
  exact h

/-- The two-form curvature potential in an orthonormal frame:
`(W α)_{ij} = Σ_p Ric_{pi} α_{pj} + Σ_p Ric_{pj} α_{ip} + Σ_{p,q} R_{pqij} α_{pq}`. -/
theorem metricTwoFormCurvaturePotential_apply_orthonormal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (i j : ι) :
    metricTwoFormCurvaturePotential g x α ![b i, b j] =
      (∑ p, metricRicciAt g x ![b p, b i] * α ![b p, b j]) +
      (∑ p, metricRicciAt g x ![b p, b j] * α ![b i, b p]) +
      ∑ p, ∑ q, metricRm04At g x ![b p, b q, b i, b j] * α ![b p, b q] := by
  change curvatureOperatorEndomorphismAt g x
    ⟨metricTwoFormCurvaturePotentialTensor g x,
      metricTwoFormCurvaturePotentialTensor_mem g x⟩ α ![b i, b j] = _
  rw [curvatureOperatorEndomorphismAt_apply_orthonormal g x b hON]
  have hKN := eta_ricci_kn_contraction (fun p q => metricRicciAt g x ![b p, b q])
    (fun p q => α ![b p, b q]) (fun p q => eta_two_form_skew α (b p) (b q)) i j
  have ht (p q : ι) : metricTwoFormCurvaturePotentialTensor g x ![b p, b q, b i, b j] =
      -2 * metricRm04At g x ![b p, b q, b i, b j] -
      (metricRicciAt g x ![b p, b i] * (if q = j then 1 else 0) +
       metricRicciAt g x ![b q, b j] * (if p = i then 1 else 0) -
       metricRicciAt g x ![b p, b j] * (if q = i then 1 else 0) -
       metricRicciAt g x ![b q, b i] * (if p = j then 1 else 0)) := by
    change -2 * metricRm04 g x ![b p, b q, b i, b j] -
      kulkarniNomizuField (metricRicci g) (metricTensorField g) x ![b p, b q, b i, b j] = _
    simp only [kulkarniNomizuField_apply, metricTensorField_apply, metricRm04_apply,
      metricRicci_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hON]
  rw [← hKN]
  simp_rw [ht]
  generalize (fun p q => metricRm04At g x ![b p, b q, b i, b j]) = R
  generalize (fun p q => metricRicciAt g x ![b p, b q]) = S at *
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at *
  ring

end PotentialFrame

/-! ### Harmonic functions on a connected closed manifold -/

section ZeroFormKernel
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The constant function `1`, as a zero-form. -/
def oneZeroForm : DifferentialForm I M 0 :=
  DifferentialForm.ofFunction (fun _ => (1 : ℝ)) contMDiff_const

private theorem eta_zeroForm_ext (α β : DifferentialForm I M 0)
    (h : ∀ x, DifferentialForm.toFunction α x = DifferentialForm.toFunction β x) : α = β := by
  apply ContMDiffSection.ext
  intro x
  ext v
  have hv : v = 0 := Subsingleton.elim _ _
  subst hv
  exact h x

/-- The constant function is closed: `d 1 = 0`. -/
theorem exteriorDerivative_oneZeroForm [I.Boundaryless] :
    DifferentialForm.exteriorDerivative (oneZeroForm (I := I) (M := M)) = 0 := by
  apply ContMDiffSection.ext
  intro x
  ext v
  obtain ⟨w, rfl⟩ : ∃ w, v = fun _ => w := ⟨v 0, by funext i; fin_cases i; rfl⟩
  have h := DifferentialForm.exteriorDerivative_ofFunction_apply (IM := I)
    (fun _ : M => (1 : ℝ)) contMDiff_const x w
  rw [mvfderiv_const] at h
  exact h

/-- On a connected manifold a closed function (`df = 0`) is a constant multiple of `1`. -/
theorem exists_eq_smul_oneZeroForm_of_exteriorDerivative_eq_zero [I.Boundaryless]
    [ConnectedSpace M] (f : DifferentialForm I M 0) (hf : DifferentialForm.exteriorDerivative f = 0) :
    ∃ c : ℝ, f = c • oneZeroForm := by
  have hzero : ∀ x, mfderiv I 𝓘(ℝ, ℝ) (DifferentialForm.toFunction f) x = 0 := by
    intro x
    ext v
    have h := DifferentialForm.exteriorDerivative_ofFunction_apply
      (DifferentialForm.toFunction f) (DifferentialForm.contMDiff_toFunction f) x v
    rw [DifferentialForm.ofFunction_toFunction, hf] at h
    exact h.symm
  have hlc := DifferentialGeometry.isLocallyConstant_of_mfderiv_eq_zero (I := I)
    ((DifferentialForm.contMDiff_toFunction f).mdifferentiable (by simp)) hzero
  obtain ⟨c, hc⟩ := hlc.exists_eq_const
  refine ⟨c, eta_zeroForm_ext _ _ fun x => ?_⟩
  rw [DifferentialForm.toFunction_smul, oneZeroForm, DifferentialForm.toFunction_ofFunction, hc]
  simp

end ZeroFormKernel

/-! ### The round three-sphere: curvature potential `W = 2` -/

section RoundSpherePotential
open Module

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1
private instance etaKerFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

private theorem round_rm04_basis (x : S3) {ι : Type*} [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace (𝓡 3) x))
    (hON : ∀ i j, (Geometry.roundMetric (E := E4) (n := 3)).inner x (b i) (b j) =
      if i = j then 1 else 0) (p q i j : ι) :
    metricRm04At (Geometry.roundMetric (E := E4) (n := 3)) x ![b p, b q, b i, b j] =
      (if q = i then 1 else 0) * (if p = j then 1 else 0) -
        (if p = i then 1 else 0) * (if q = j then 1 else 0) := by
  have hvec : (![b p, b q, b i, b j] : Fin 4 → TangentSpace (𝓡 3) x) =
      vec4 (b p) (b q) (b i) (b j) := by
    funext z; fin_cases z <;> rfl
  rw [hvec, PDE.RicciFlow.metricRm04At_inner]
  change (Geometry.roundMetric (E := E4) (n := 3)).inner x
    (riemannOp (Geometry.Connection.LeviCivita (Geometry.roundMetric (E := E4) (n := 3))) x (b p) (b q) (b i))
      (b j) = _
  rw [Geometry.round_riemann_one, map_sub, map_smul, map_smul]
  change (Geometry.roundMetric (E := E4) (n := 3)).inner x (b q) (b i) *
      (Geometry.roundMetric (E := E4) (n := 3)).inner x (b p) (b j) -
    (Geometry.roundMetric (E := E4) (n := 3)).inner x (b p) (b i) *
      (Geometry.roundMetric (E := E4) (n := 3)).inner x (b q) (b j) = _
  rw [hON, hON, hON, hON]

private theorem round_ricci_basis (x : S3)
    (b : Module.Basis (Fin (finrank ℝ (TangentSpace (𝓡 3) x))) ℝ (TangentSpace (𝓡 3) x))
    (hON : ∀ i j, (Geometry.roundMetric (E := E4) (n := 3)).inner x (b i) (b j) =
      if i = j then 1 else 0) (p q : Fin (finrank ℝ (TangentSpace (𝓡 3) x))) :
    metricRicciAt (Geometry.roundMetric (E := E4) (n := 3)) x ![b p, b q] =
      2 * (if p = q then 1 else 0) := by
  set g := Geometry.roundMetric (E := E4) (n := 3)
  have hLower := rm04LowersRm13At_of_realizes g (metricCov g) (metricRm13 g)
    (metricRm04 g) (metricCurvatureSections g).rm13Realizes
    (metricCurvatureSections g).rm04Realizes x
  have hvec (a b' c d : TangentSpace (𝓡 3) x) : vec4 a b' c d = ![a, b', c, d] := by
    funext z; fin_cases z <;> rfl
  have hvec2 (u v : TangentSpace (𝓡 3) x) : vec2 u v = ![u, v] := by
    funext z; fin_cases z <;> rfl
  have h := ricci_diag_eq_sum_rm04_diag_of_orthonormal g b (metricRicci g)
    (metricRm13 g) (metricRm04 g) (metricCurvatureSections g).ricciRealizes hLower hON p q
  simp only [metricRm04_apply, metricRicci_apply, hvec2, hvec] at h
  have hcard : finrank ℝ (TangentSpace (𝓡 3) x) = 3 := finrank_euclideanSpace_fin
  rw [h, Finset.sum_congr rfl fun a _ => round_rm04_basis x b hON a p q a]
  simp [Finset.sum_sub_distrib, hcard]
  split_ifs <;> norm_num

/-- On the round unit three-sphere the two-form curvature potential is `2` pointwise. -/
theorem roundSphere_metricTwoFormCurvaturePotential (x : S3)
    (a : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricTwoFormCurvaturePotential (Geometry.roundMetric (E := E4) (n := 3)) x a =
      (2 : ℝ) • a := by
  obtain ⟨b, hON⟩ := DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (Geometry.roundMetric (E := E4) (n := 3)) x
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro slots _
  have hs : (fun i : Fin 2 => b (slots i)) = ![b (slots 0), b (slots 1)] := by
    funext i; fin_cases i <;> rfl
  change metricTwoFormCurvaturePotential (Geometry.roundMetric (E := E4) (n := 3)) x a (fun i => b (slots i)) =
    ((2 : ℝ) • a) (fun i => b (slots i))
  rw [hs, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    metricTwoFormCurvaturePotential_apply_orthonormal _ x b hON]
  simp_rw [round_ricci_basis x b hON, round_rm04_basis x b hON]
  have hsk := eta_two_form_skew a (b (slots 1)) (b (slots 0))
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul,
    Finset.sum_sub_distrib]
  rw [hsk]
  ring

/-- On the round unit three-sphere the curvature potential acts on two-forms as `W α = 2 α`. -/
theorem roundSphere_smoothTwoFormCurvaturePotential (α : DifferentialForm (𝓡 3) S3 2) :
    smoothTwoFormCurvaturePotential (Geometry.roundMetric (E := E4) (n := 3)) α =
      (2 : ℝ) • α := by
  apply ContMDiffSection.ext
  intro x
  rw [smoothTwoFormCurvaturePotential_apply, roundSphere_metricTwoFormCurvaturePotential]
  rfl

/-- On the round unit three-sphere there are no harmonic two-forms: `ker Δ₂ = 0`. -/
theorem ker_metricHodgeLaplacian3Two_roundSphere (o : ManifoldOrientation (𝓡 3) S3 3) :
    LinearMap.ker (metricHodgeLaplacian3Two (Geometry.roundMetric (E := E4) (n := 3)) o) = ⊥ :=
  ker_metricHodgeLaplacian3Two_eq_bot_of_potential_ge _ o two_pos fun β => by
    rw [roundSphere_smoothTwoFormCurvaturePotential, metricFormL2Inner_smul_left]

private theorem eta_connected_S3 : ConnectedSpace S3 :=
  isConnected_iff_connectedSpace.mp (isConnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact Nat.one_lt_cast.mpr (by norm_num)) 0 zero_le_one)

/-- On the round unit three-sphere, `ker B` is spanned by the constant function `(1, 0)`. -/
theorem ker_evenSignatureOperator3_roundSphere (o : ManifoldOrientation (𝓡 3) S3 3) :
    LinearMap.ker (evenSignatureOperator3 (Geometry.roundMetric (E := E4) (n := 3)) o) =
      Submodule.span ℝ {((oneZeroForm : DifferentialForm (𝓡 3) S3 0),
        (0 : DifferentialForm (𝓡 3) S3 2))} := by
  have := eta_connected_S3
  rw [ker_evenSignatureOperator3, ker_metricHodgeLaplacian3Two_roundSphere]
  apply le_antisymm
  · intro u hu
    rw [Submodule.mem_prod, LinearMap.mem_ker, Submodule.mem_bot,
      metricHodgeLaplacian3Zero_eq_zero_iff] at hu
    obtain ⟨c, hc⟩ := exists_eq_smul_oneZeroForm_of_exteriorDerivative_eq_zero u.1 hu.1
    refine Submodule.mem_span_singleton.mpr ⟨c, Prod.ext ?_ ?_⟩
    · exact hc.symm
    · rw [hu.2]
      exact smul_zero c
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.mem_prod.mpr ⟨?_, Submodule.zero_mem _⟩
    rw [LinearMap.mem_ker, metricHodgeLaplacian3Zero_eq_zero_iff]
    exact exteriorDerivative_oneZeroForm (I := 𝓡 3) (M := S3)

/-- On the round unit three-sphere, `dim ker B = 1`. -/
theorem finrank_ker_evenSignatureOperator3_roundSphere (o : ManifoldOrientation (𝓡 3) S3 3) :
    finrank ℝ (LinearMap.ker
      (evenSignatureOperator3 (Geometry.roundMetric (E := E4) (n := 3)) o)) = 1 := by
  rw [ker_evenSignatureOperator3_roundSphere, finrank_span_singleton]
  intro h
  let pt : S3 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := congrArg (fun u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2 =>
    DifferentialForm.toFunction u.1 pt) h
  simp only [oneZeroForm, DifferentialForm.toFunction_ofFunction] at h1
  exact one_ne_zero h1

end RoundSpherePotential

/-! ### Calibration: `η̄(S³) = 1/2` -/

section RoundSphereReducedEta
open IndexTheory.SpectralEta Module

private theorem eta_evenSig_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    inner ℝ (evenFormToL2 g (evenSignatureOperator3 g o u)) (evenFormToL2 g v) =
      inner ℝ (evenFormToL2 g u) (evenFormToL2 g (evenSignatureOperator3 g o v)) := by
  rw [inner_evenFormToL2, inner_evenFormToL2]
  exact evenSignatureOperator3_symmetric g o u v

/-- **`dim ker B = 1` on the round three-sphere**: the kernel is the constants. -/
theorem kernelDimEven_roundSphere :
    kernelDimEven roundSphereMetric3 roundSphereOrientation3 = 1 := by
  have hspec := evenSigEigenvalue_spec roundSphereMetric3 roundSphereOrientation3
  have h := (finrank_eigen_eq_card (evenFormToL2 roundSphereMetric3)
    (evenFormToL2_injective roundSphereMetric3)
    (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3)
    (eta_evenSig_symm roundSphereMetric3 roundSphereOrientation3)
    (evenSigBasis roundSphereMetric3 roundSphereOrientation3)
    (evenSigForm roundSphereMetric3 roundSphereOrientation3)
    (evenSigEigenvalue roundSphereMetric3 roundSphereOrientation3) hspec.1 hspec.2.1 0
    (evenSigEigenvalue_fiber_finite roundSphereMetric3 roundSphereOrientation3 0)).2
  rw [zero_smul, sub_zero, finrank_ker_evenSignatureOperator3_roundSphere] at h
  rw [kernelDimEven, spectralKernelDim]
  exact h.symm

/-- **Calibration: `η̄_even(S³) = 1/2`** for the round metric and the outward orientation. -/
theorem reducedEtaEven_roundSphere_eq_half :
    reducedEtaEven roundSphereMetric3 roundSphereOrientation3 = 1 / 2 := by
  rw [reducedEtaEven_roundSphere, kernelDimEven_roundSphere, Nat.cast_one]

end RoundSphereReducedEta

end IndexTheory
