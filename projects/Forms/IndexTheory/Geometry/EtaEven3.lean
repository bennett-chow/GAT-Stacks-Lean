import IndexTheory.Geometry.OddSignatureOperatorSpectrum3
import IndexTheory.Geometry.OddSignatureOperatorSymmetry3
import IndexTheory.Analysis.SpectralEta
import Mathlib.RingTheory.Noetherian.Basic

/-!
# The eta invariant of the even-form odd signature operator

For any linear operator realized on a Hilbert basis of eigenvectors, eigenspace dimensions equal
label-fibre cardinalities; hence any two eigenbases of the odd signature operator `B` on a closed
oriented Riemannian three-manifold have the same eigenvalues with multiplicity. The unreduced
eta invariant `etaEven g o`, the reduced eta invariant and the kernel dimension are therefore
canonical (they agree with the value computed from any eigenbasis). Reversing the orientation
negates `etaEven`. On the round three-sphere the reflection pairs the `μ`- and `(-μ)`-eigenspaces,
so `etaEven = 0` and the reduced invariant is `dim ker B / 2`. The identification of `etaEven`
with the value at zero of the analytic continuation needs the small-time heat-trace bound,
which is not proved here.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff BigOperators RealInnerProductSpace

namespace IndexTheory

/-! ### Multiplicities of a symmetric operator diagonalized by a realized Hilbert basis -/

section Multiplicity
open Module

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs]
  {ι : Type*}

private theorem mult_linearIndependent (J : V →ₗ[ℝ] Hs) (b : HilbertBasis ι ℝ Hs)
    (φ : ι → V) (hφ : ∀ i, J (φ i) = b i) (S : Set ι) :
    LinearIndependent ℝ (fun i : S => φ i) := by
  have h : LinearIndependent ℝ (fun i : S => J (φ i)) := by
    simp only [hφ]
    exact (b.orthonormal.comp _ Subtype.val_injective).linearIndependent
  exact LinearIndependent.of_comp J h

private theorem mult_mem (T : V →ₗ[ℝ] V) (φ : ι → V) (lam : ι → ℝ)
    (hTφ : ∀ i, T (φ i) = lam i • φ i) (μ : ℝ) (i : ι) (hi : lam i = μ) :
    φ i ∈ LinearMap.ker (T - μ • LinearMap.id) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, hTφ, hi]
  simp

private theorem mult_coeff_zero (J : V →ₗ[ℝ] Hs) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, inner ℝ (J (T u)) (J v) = inner ℝ (J u) (J (T v)))
    (b : HilbertBasis ι ℝ Hs) (φ : ι → V) (lam : ι → ℝ)
    (hφ : ∀ i, J (φ i) = b i) (hTφ : ∀ i, T (φ i) = lam i • φ i)
    (μ : ℝ) (u : V) (hu : u ∈ LinearMap.ker (T - μ • LinearMap.id))
    (i : ι) (hi : lam i ≠ μ) : inner ℝ (b i) (J u) = 0 := by
  have hTu : T u = μ • u := by
    have := LinearMap.mem_ker.mp hu
    rw [LinearMap.sub_apply] at this
    simpa [sub_eq_zero] using this
  have h := hT (φ i) u
  rw [hTφ, hTu, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, hφ] at h
  have : (lam i - μ) * inner ℝ (b i) (J u) = 0 := by linarith
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hi
  · exact h0

/-- If the `μ`-fibre of the labels is finite, the `μ`-eigenspace of `T` is spanned by the
corresponding basis vectors, and its dimension is the fibre's cardinality. -/
theorem finrank_eigen_eq_card (J : V →ₗ[ℝ] Hs)
    (hJ : Function.Injective J) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, inner ℝ (J (T u)) (J v) = inner ℝ (J u) (J (T v)))
    (b : HilbertBasis ι ℝ Hs) (φ : ι → V) (lam : ι → ℝ)
    (hφ : ∀ i, J (φ i) = b i) (hTφ : ∀ i, T (φ i) = lam i • φ i)
    (μ : ℝ) (hfin : {i | lam i = μ}.Finite) :
    FiniteDimensional ℝ (LinearMap.ker (T - μ • LinearMap.id)) ∧
      finrank ℝ (LinearMap.ker (T - μ • LinearMap.id)) = Nat.card {i | lam i = μ} := by
  classical
  let S := hfin.toFinset
  have hspan : Submodule.span ℝ (Set.range (fun i : {i | lam i = μ} => φ i)) =
      LinearMap.ker (T - μ • LinearMap.id) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact mult_mem T φ lam hTφ μ i i.2
    · intro u hu
      have hsum : HasSum (fun i => b.repr (J u) i • b i) (J u) := b.hasSum_repr (J u)
      have hzero : ∀ i ∉ S, b.repr (J u) i • b i = 0 := by
        intro i hi
        rw [Set.Finite.mem_toFinset] at hi
        rw [b.repr_apply_apply, mult_coeff_zero J T hT b φ lam hφ hTφ μ u hu i hi, zero_smul]
      have hfs : HasSum (fun i => b.repr (J u) i • b i) (∑ i ∈ S, b.repr (J u) i • b i) :=
        hasSum_sum_of_ne_finset_zero hzero
      have heq : J u = J (∑ i ∈ S, b.repr (J u) i • φ i) := by
        refine (hsum.unique hfs).trans ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hφ]
      rw [hJ heq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i, (Set.Finite.mem_toFinset hfin).mp hi⟩, rfl⟩
  have : Fintype {i | lam i = μ} := hfin.fintype
  have hli := mult_linearIndependent J b φ hφ {i | lam i = μ}
  have hfd : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (fun i : {i | lam i = μ} => φ i))) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  rw [hspan] at hfd
  refine ⟨hfd, ?_⟩
  rw [← hspan, finrank_span_eq_card hli, Nat.card_eq_fintype_card]

/-- A finite-dimensional eigenspace forces a finite fibre of labels. -/
theorem finite_fiber_of_finiteDimensional (J : V →ₗ[ℝ] Hs) (T : V →ₗ[ℝ] V)
    (b : HilbertBasis ι ℝ Hs) (φ : ι → V) (lam : ι → ℝ)
    (hφ : ∀ i, J (φ i) = b i) (hTφ : ∀ i, T (φ i) = lam i • φ i) (μ : ℝ)
    (hfd : FiniteDimensional ℝ (LinearMap.ker (T - μ • LinearMap.id))) :
    {i | lam i = μ}.Finite := by
  have hli := mult_linearIndependent J b φ hφ {i | lam i = μ}
  let f : {i | lam i = μ} → LinearMap.ker (T - μ • LinearMap.id) :=
    fun i => ⟨φ i, mult_mem T φ lam hTφ μ i i.2⟩
  have hf : LinearIndependent ℝ f :=
    LinearIndependent.of_comp (LinearMap.ker (T - μ • LinearMap.id)).subtype hli
  exact Set.finite_coe_iff.mp hf.finite_of_isNoetherian

end Multiplicity

/-- **Two realized eigenbases have the same spectrum with multiplicity.** -/
theorem exists_equiv_of_eigenbases {V : Type*} [AddCommGroup V] [Module ℝ V]
    {Hs : Type*} [NormedAddCommGroup Hs] [InnerProductSpace ℝ Hs]
    (J : V →ₗ[ℝ] Hs) (hJ : Function.Injective J) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, inner ℝ (J (T u)) (J v) = inner ℝ (J u) (J (T v)))
    {ι : Type*} (b : HilbertBasis ι ℝ Hs) (φ : ι → V) (lam : ι → ℝ)
    (hφ : ∀ i, J (φ i) = b i) (hTφ : ∀ i, T (φ i) = lam i • φ i)
    (hfin : ∀ μ, {i | lam i = μ}.Finite)
    {ι' : Type*} (b' : HilbertBasis ι' ℝ Hs) (φ' : ι' → V) (lam' : ι' → ℝ)
    (hφ' : ∀ i, J (φ' i) = b' i) (hTφ' : ∀ i, T (φ' i) = lam' i • φ' i) :
    ∃ e : ι' ≃ ι, ∀ i, lam (e i) = lam' i := by
  have hfin' : ∀ μ, {i | lam' i = μ}.Finite := fun μ =>
    finite_fiber_of_finiteDimensional J T b' φ' lam' hφ' hTφ' μ
      (finrank_eigen_eq_card J hJ T hT b φ lam hφ hTφ μ (hfin μ)).1
  have hfib : ∀ μ, Nat.card {i | lam' i = μ} = Nat.card {i | lam i = μ} := by
    intro μ
    rw [← (finrank_eigen_eq_card J hJ T hT b φ lam hφ hTφ μ (hfin μ)).2,
      ← (finrank_eigen_eq_card J hJ T hT b' φ' lam' hφ' hTφ' μ (hfin' μ)).2]
  have heq : ∀ μ, {i // lam' i = μ} ≃ {i // lam i = μ} := by
    intro μ
    have h1 : Finite {i // lam' i = μ} := (hfin' μ).to_subtype
    have h2 : Finite {i // lam i = μ} := (hfin μ).to_subtype
    have h1' : Finite ↑{i | lam' i = μ} := (hfin' μ).to_subtype
    have h2' : Finite ↑{i | lam i = μ} := (hfin μ).to_subtype
    exact (Finite.equivFin _).trans ((finCongr (hfib μ)).trans (Finite.equivFin _).symm)
  exact ⟨Equiv.ofFiberEquiv heq, fun i => Equiv.ofFiberEquiv_map heq i⟩

/-! ### The canonical even eta invariant -/

section EtaEven
open IndexTheory.SpectralEta
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- An `L²` Hilbert basis of even forms realized by smooth eigenforms of `B_{g,o}`. -/
def IsEvenSignatureEigenbasis (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {ι : Type*} (b : HilbertBasis ι ℝ (evenFormL2 g))
    (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ) : Prop :=
  (∀ i, evenFormToL2 g (φ i) = b i) ∧ ∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i

private theorem evenSig_symm (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (u v : DifferentialForm I M 0 × DifferentialForm I M 2) :
    inner ℝ (evenFormToL2 g (evenSignatureOperator3 g o u)) (evenFormToL2 g v) =
      inner ℝ (evenFormToL2 g u) (evenFormToL2 g (evenSignatureOperator3 g o v)) := by
  rw [inner_evenFormToL2, inner_evenFormToL2]
  exact evenSignatureOperator3_symmetric g o u v

/-- The index type of the chosen canonical eigenbasis. -/
def evenSigIdx (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : Type :=
  Classical.choose (exists_evenSignatureOperator3_eigenbasis g o)

/-- The chosen canonical eigenbasis. -/
def evenSigBasis (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    HilbertBasis (evenSigIdx g o) ℝ (evenFormL2 g) :=
  Classical.choose (Classical.choose_spec (exists_evenSignatureOperator3_eigenbasis g o))

/-- The chosen smooth eigenforms. -/
def evenSigForm (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    evenSigIdx g o → DifferentialForm I M 0 × DifferentialForm I M 2 :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (exists_evenSignatureOperator3_eigenbasis g o)))

/-- The chosen eigenvalues of `B_{g,o}`, listed with multiplicity. -/
def evenSigEigenvalue (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    evenSigIdx g o → ℝ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_evenSignatureOperator3_eigenbasis g o))))

theorem evenSigEigenvalue_spec (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    (∀ i, evenFormToL2 g (evenSigForm g o i) = evenSigBasis g o i) ∧
      (∀ i, evenSignatureOperator3 g o (evenSigForm g o i) =
        evenSigEigenvalue g o i • evenSigForm g o i) ∧
      (∀ L : ℝ, {i | |evenSigEigenvalue g o i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, evenSigEigenvalue g o i = 0 ∨ c ≤ |evenSigEigenvalue g o i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |evenSigEigenvalue g o i| ^ (-σ)) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (exists_evenSignatureOperator3_eigenbasis g o))))

theorem isEvenSignatureEigenbasis_canonical (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    IsEvenSignatureEigenbasis g o (evenSigBasis g o) (evenSigForm g o) (evenSigEigenvalue g o) :=
  ⟨(evenSigEigenvalue_spec g o).1, (evenSigEigenvalue_spec g o).2.1⟩

/-- Every eigenvalue of `B` has finite multiplicity in the canonical basis. -/
theorem evenSigEigenvalue_fiber_finite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (μ : ℝ) : {i | evenSigEigenvalue g o i = μ}.Finite :=
  ((evenSigEigenvalue_spec g o).2.2.1 |μ|).subset fun i hi => by
    simp only [Set.mem_ofPred_eq] at hi ⊢
    rw [hi]

/-- **Basis independence.** Any realized eigenbasis of `B` has the same eigenvalues, with
multiplicity, as the canonical one. -/
theorem exists_equiv_evenSigEigenvalue (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {ι : Type*} (b : HilbertBasis ι ℝ (evenFormL2 g))
    (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ)
    (h : IsEvenSignatureEigenbasis g o b φ lam) :
    ∃ e : ι ≃ evenSigIdx g o, ∀ i, evenSigEigenvalue g o (e i) = lam i :=
  exists_equiv_of_eigenbases (evenFormToL2 g) (evenFormToL2_injective g)
    (evenSignatureOperator3 g o) (evenSig_symm g o) (evenSigBasis g o) (evenSigForm g o)
    (evenSigEigenvalue g o) (evenSigEigenvalue_spec g o).1 (evenSigEigenvalue_spec g o).2.1
    (evenSigEigenvalue_fiber_finite g o) b φ lam h.1 h.2

/-- Any two realized eigenbases of `B` have the same spectrum with multiplicity. -/
theorem exists_equiv_of_isEvenSignatureEigenbasis (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {ι ι' : Type*}
    {b : HilbertBasis ι ℝ (evenFormL2 g)} {φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2}
    {lam : ι → ℝ} (h : IsEvenSignatureEigenbasis g o b φ lam)
    {b' : HilbertBasis ι' ℝ (evenFormL2 g)} {φ' : ι' → DifferentialForm I M 0 × DifferentialForm I M 2}
    {lam' : ι' → ℝ} (h' : IsEvenSignatureEigenbasis g o b' φ' lam') :
    ∃ e : ι' ≃ ι, ∀ i, lam (e i) = lam' i := by
  obtain ⟨e₁, he₁⟩ := exists_equiv_evenSigEigenvalue g o b φ lam h
  obtain ⟨e₂, he₂⟩ := exists_equiv_evenSigEigenvalue g o b' φ' lam' h'
  refine ⟨e₂.trans e₁.symm, fun i => ?_⟩
  rw [Equiv.trans_apply, ← he₁, Equiv.apply_symm_apply, he₂]

/-- The (unreduced) eta invariant `η_even(M, g, o)` of the APS even-form odd signature operator,
`spectralEtaZero` of its spectrum. -/
def etaEven (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : ℂ :=
  spectralEtaZero (evenSigEigenvalue g o)

/-- The reduced eta invariant `η̄ = (η + h)/2`, `h = dim ker B`. -/
def reducedEtaEven (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : ℂ :=
  reducedSpectralEtaZero (evenSigEigenvalue g o)

/-- The kernel dimension `h = dim ker B` (multiplicity of the eigenvalue `0`). -/
def kernelDimEven (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) : ℕ :=
  spectralKernelDim (evenSigEigenvalue g o)

private theorem spectralKernelDim_comp_equiv' {ι κ : Type*} (lam₀ : κ → ℝ) (e : ι ≃ κ) :
    spectralKernelDim (lam₀ ∘ e) = spectralKernelDim lam₀ := by
  unfold spectralKernelDim
  exact Nat.card_congr (e.subtypeEquiv fun i => Iff.rfl)

private theorem reducedSpectralEtaZero_comp_equiv' {ι κ : Type*} (lam₀ : κ → ℝ) (e : ι ≃ κ) :
    reducedSpectralEtaZero (lam₀ ∘ e) = reducedSpectralEtaZero lam₀ := by
  unfold reducedSpectralEtaZero
  rw [spectralEtaZero_comp_equiv, spectralKernelDim_comp_equiv']

private theorem comp_eq_of_equiv {ι κ : Type*} (lam₀ : κ → ℝ) (lam : ι → ℝ) (e : ι ≃ κ)
    (he : ∀ i, lam₀ (e i) = lam i) : lam₀ ∘ e = lam := funext he

/-- **Canonicity of `etaEven`.** It equals `spectralEtaZero` of any realized eigenbasis. -/
theorem etaEven_eq (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {ι : Type*} {b : HilbertBasis ι ℝ (evenFormL2 g)}
    {φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2} {lam : ι → ℝ}
    (h : IsEvenSignatureEigenbasis g o b φ lam) : etaEven g o = spectralEtaZero lam := by
  obtain ⟨e, he⟩ := exists_equiv_evenSigEigenvalue g o b φ lam h
  rw [etaEven, ← comp_eq_of_equiv _ _ e he, spectralEtaZero_comp_equiv]

/-- **Canonicity of `reducedEtaEven`.** -/
theorem reducedEtaEven_eq (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {ι : Type*} {b : HilbertBasis ι ℝ (evenFormL2 g)}
    {φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2} {lam : ι → ℝ}
    (h : IsEvenSignatureEigenbasis g o b φ lam) :
    reducedEtaEven g o = reducedSpectralEtaZero lam := by
  obtain ⟨e, he⟩ := exists_equiv_evenSigEigenvalue g o b φ lam h
  rw [reducedEtaEven, ← comp_eq_of_equiv _ _ e he, reducedSpectralEtaZero_comp_equiv']

/-- **Canonicity of the kernel dimension.** -/
theorem kernelDimEven_eq (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    {ι : Type*} {b : HilbertBasis ι ℝ (evenFormL2 g)}
    {φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2} {lam : ι → ℝ}
    (h : IsEvenSignatureEigenbasis g o b φ lam) :
    kernelDimEven g o = spectralKernelDim lam := by
  obtain ⟨e, he⟩ := exists_equiv_evenSigEigenvalue g o b φ lam h
  rw [kernelDimEven, ← comp_eq_of_equiv _ _ e he, spectralKernelDim_comp_equiv']

/-- Reversing the orientation negates the eigenvalues. -/
theorem isEvenSignatureEigenbasis_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {ι : Type*} {b : HilbertBasis ι ℝ (evenFormL2 g)}
    {φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2} {lam : ι → ℝ}
    (h : IsEvenSignatureEigenbasis g o b φ lam) :
    IsEvenSignatureEigenbasis g o.opposite b φ (-lam) := by
  refine ⟨h.1, fun i => ?_⟩
  rw [evenSignatureOperator3_opposite, LinearMap.neg_apply, h.2 i, Pi.neg_apply, neg_smul]

/-- **Orientation reversal:** `η_even(-o) = -η_even(o)`. -/
theorem etaEven_opposite (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) :
    etaEven g o.opposite = -etaEven g o := by
  rw [etaEven_eq g o.opposite (isEvenSignatureEigenbasis_opposite g o
    (isEvenSignatureEigenbasis_canonical g o)), spectralEtaZero_neg, etaEven]

/-- Orientation reversal for the reduced invariant: `η̄(-o) = -η̄(o) + h`. -/
theorem reducedEtaEven_opposite (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    reducedEtaEven g o.opposite = -reducedEtaEven g o + kernelDimEven g o := by
  rw [reducedEtaEven_eq g o.opposite (isEvenSignatureEigenbasis_opposite g o
    (isEvenSignatureEigenbasis_canonical g o)), reducedSpectralEtaZero_neg, reducedEtaEven,
    kernelDimEven]

end EtaEven


/-! ### Calibration: the round three-sphere -/

section RoundSphereEta
open IndexTheory.SpectralEta Module

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => Metric.sphere (0 : E4) 1
private instance etaFact : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The round metric of the unit three-sphere. -/
abbrev roundSphereMetric3 : SmoothRiemannianMetric (𝓡 3) S3 :=
  DifferentialGeometry.Geometry.roundMetric (E := E4) (n := 3)

/-- The outward (boundary-of-the-ball) orientation of the unit three-sphere. -/
abbrev roundSphereOrientation3 : ManifoldOrientation (𝓡 3) S3 3 := sphereOrientation 3 (by decide)

/-- Pullback by the reflection on even forms. -/
private def reflPull : (DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) →ₗ[ℝ]
    (DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :=
  LinearMap.prodMap (DifferentialForm.pullbackLinearMap sphereReflection sphereReflection.contMDiff 0)
    (DifferentialForm.pullbackLinearMap sphereReflection sphereReflection.contMDiff 2)

private theorem reflPull_anticomm (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 (reflPull u) = -reflPull (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 u) :=
  evenSignatureOperator3_pullback_of_reverses roundSphereMetric3 roundSphereMetric3 roundSphereOrientation3 roundSphereOrientation3 sphereReflection.contMDiff
    sphereReflection.isLocalDiffeomorph sphereReflection_isometry sphereReflection_reverses u

private theorem sphereReflection_involutive :
    (⇑sphereReflection ∘ ⇑sphereReflection : S3 → S3) = id := by
  funext x
  apply Subtype.ext
  change lineReflection4 (lineReflection4 (x : E4)) = (x : E4)
  exact Submodule.reflection_reflection _ _

private theorem pullback_congr_fun {k : ℕ} {f f' : S3 → S3} (hff : f = f')
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hf' : ContMDiff (𝓡 3) (𝓡 3) ∞ f')
    (α : DifferentialForm (𝓡 3) S3 k) :
    DifferentialForm.pullback f hf α = DifferentialForm.pullback f' hf' α := by
  subst hff
  rfl

private theorem pullback_reflection_twice {k : ℕ} (α : DifferentialForm (𝓡 3) S3 k) :
    DifferentialForm.pullback sphereReflection sphereReflection.contMDiff
      (DifferentialForm.pullback sphereReflection sphereReflection.contMDiff α) = α := by
  rw [← DifferentialForm.pullback_comp,
    pullback_congr_fun sphereReflection_involutive _ contMDiff_id, DifferentialForm.pullback_id]

private theorem reflPull_reflPull (u : DifferentialForm (𝓡 3) S3 0 × DifferentialForm (𝓡 3) S3 2) :
    reflPull (reflPull u) = u := by
  obtain ⟨f, w⟩ := u
  exact Prod.ext (pullback_reflection_twice f) (pullback_reflection_twice w)

private theorem reflPull_mem (μ : ℝ) (u) (hu : u ∈ LinearMap.ker
    (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - μ • LinearMap.id)) :
    reflPull u ∈ LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - (-μ) • LinearMap.id) := by
  have hBu : evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 u = μ • u := by
    have := LinearMap.mem_ker.mp hu
    rw [LinearMap.sub_apply] at this
    simpa [sub_eq_zero] using this
  rw [LinearMap.mem_ker, LinearMap.sub_apply, reflPull_anticomm, hBu, map_smul]
  simp

private theorem finrank_eigen_neg (μ : ℝ) :
    finrank ℝ (LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - μ • LinearMap.id)) =
      finrank ℝ (LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - (-μ) • LinearMap.id)) := by
  let A := LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - μ • LinearMap.id)
  let B := LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - (-μ) • LinearMap.id)
  have hB' : ∀ v ∈ B, reflPull v ∈ A := by
    intro v hv
    have := reflPull_mem (-μ) v hv
    rwa [neg_neg] at this
  let f : A →ₗ[ℝ] B := reflPull.restrict (fun u hu => reflPull_mem μ u hu)
  let f' : B →ₗ[ℝ] A := reflPull.restrict hB'
  have h1 : f.comp f' = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (show reflPull (reflPull v.1) = v.1 from reflPull_reflPull v.1)
  have h2 : f'.comp f = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext (show reflPull (reflPull v.1) = v.1 from reflPull_reflPull v.1)
  let e : A ≃ₗ[ℝ] B := LinearEquiv.ofLinearMap (f := f) (g := f') h1 h2
  exact e.finrank_eq

/-- **The spectrum of `B` on the round three-sphere is symmetric.** -/
theorem exists_equiv_neg_evenSigEigenvalue_roundSphere :
    ∃ e : evenSigIdx roundSphereMetric3 roundSphereOrientation3 ≃ evenSigIdx roundSphereMetric3 roundSphereOrientation3,
      ∀ i, evenSigEigenvalue roundSphereMetric3 roundSphereOrientation3 (e i) = -evenSigEigenvalue roundSphereMetric3 roundSphereOrientation3 i := by
  classical
  set lam := evenSigEigenvalue roundSphereMetric3 roundSphereOrientation3
  have hspec := evenSigEigenvalue_spec roundSphereMetric3 roundSphereOrientation3
  have hcard : ∀ μ, Nat.card {i // lam i = μ} =
      finrank ℝ (LinearMap.ker (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3 - μ • LinearMap.id)) := fun μ =>
    ((finrank_eigen_eq_card (evenFormToL2 roundSphereMetric3) (evenFormToL2_injective roundSphereMetric3)
      (evenSignatureOperator3 roundSphereMetric3 roundSphereOrientation3) (evenSig_symm roundSphereMetric3 roundSphereOrientation3) (evenSigBasis roundSphereMetric3 roundSphereOrientation3)
      (evenSigForm roundSphereMetric3 roundSphereOrientation3) lam hspec.1 hspec.2.1 μ (evenSigEigenvalue_fiber_finite roundSphereMetric3 roundSphereOrientation3 μ)).2).symm
  have heq : ∀ μ, {i // -lam i = μ} ≃ {i // lam i = μ} := by
    intro μ
    have e1 : {i // -lam i = μ} ≃ {i // lam i = -μ} :=
      Equiv.subtypeEquivRight fun i => by constructor <;> intro h <;> linarith
    have h1 : Finite {i // lam i = -μ} := (evenSigEigenvalue_fiber_finite roundSphereMetric3 roundSphereOrientation3 (-μ)).to_subtype
    have h2 : Finite {i // lam i = μ} := (evenSigEigenvalue_fiber_finite roundSphereMetric3 roundSphereOrientation3 μ).to_subtype
    have hc : Nat.card {i // lam i = -μ} = Nat.card {i // lam i = μ} := by
      rw [hcard, hcard, ← finrank_eigen_neg μ]
    exact e1.trans ((Finite.equivFin _).trans ((finCongr hc).trans (Finite.equivFin _).symm))
  exact ⟨Equiv.ofFiberEquiv heq, fun i => Equiv.ofFiberEquiv_map heq i⟩

/-- **Calibration: `η_even(S³) = 0`** for the round metric and the outward orientation. -/
theorem etaEven_roundSphere : etaEven roundSphereMetric3 roundSphereOrientation3 = 0 := by
  obtain ⟨e, he⟩ := exists_equiv_neg_evenSigEigenvalue_roundSphere
  exact spectralEtaZero_eq_zero_of_symm _ e he

/-- **Calibration: `η̄_even(S³) = h/2`** with `h = dim ker B`. -/
theorem reducedEtaEven_roundSphere : reducedEtaEven roundSphereMetric3 roundSphereOrientation3 = (kernelDimEven roundSphereMetric3 roundSphereOrientation3 : ℂ) / 2 := by
  obtain ⟨e, he⟩ := exists_equiv_neg_evenSigEigenvalue_roundSphere
  exact reducedSpectralEtaZero_of_symm _ e he

end RoundSphereEta

end IndexTheory
