import IndexTheory.Analysis.CompactSpectralKernel
import IndexTheory.Analysis.LeviEigenGraphLift
import IndexTheory.Analysis.LeviHeatNullCore
import IndexTheory.Geometry.APSGraphDiracDetection
import Mathlib.Geometry.Manifold.Metrizable

/-! # Spectral comparison of the two geometric APS heat operators -/
noncomputable section
open Set Module.End
open scoped InnerProductSpace BoundedContinuousFunction
namespace IndexTheory

private theorem projected_eigenmap
    {H₁ H₂ G₁ G₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (T₁ : H₁ →L[ℝ] H₁) (T₂ : H₂ →L[ℝ] H₂)
    (a₁ b₁ : G₁ →L[ℝ] H₁) (a₂ b₂ : G₂ →L[ℝ] H₂)
    (d₁ : G₁ →L[ℝ] H₂) (d₂ : G₂ →L[ℝ] H₁)
    (hc₂ : IsCompactOperator T₂) (hs₂ : T₂.IsSymmetric)
    (hpos₁ : ∀ m : ℝ, m ≠ 0 → ∀ f ∈ eigenspace T₁.toLinearMap m, f ≠ 0 → 0 < m)
    (hpos₂ : ∀ m : ℝ, m ≠ 0 → ∀ f ∈ eigenspace T₂.toLinearMap m, f ≠ 0 → 0 < m)
    {τ m : ℝ} (hτ : 0 < τ) (hm : m ≠ 0)
    (L : eigenspace T₁.toLinearMap m →ₗ[ℝ] G₁)
    (hL : ∀ f, a₁ (L f) = (f : H₁) ∧ b₁ (L f) = (-Real.log m / τ) • (f : H₁))
    (hL₂ : ∀ n : ℝ, n ≠ 0 → ∃ R : eigenspace T₂.toLinearMap n →ₗ[ℝ] G₂,
      ∀ f, a₂ (R f) = (f : H₂) ∧ b₂ (R f) = (-Real.log n / τ) • (f : H₂))
    (hcross : ∀ p q, ⟪d₁ p, a₂ q⟫_ℝ = ⟪a₁ p, d₂ q⟫_ℝ ∧
      ⟪b₁ p, d₂ q⟫_ℝ = ⟪d₁ p, b₂ q⟫_ℝ)
    (hdetect : 0 < m → ∀ f, T₂ (d₁ (L f)) = 0 → a₁ (L f) = 0) :
    ∃ F : eigenspace T₁.toLinearMap m →ₗ[ℝ] eigenspace T₂.toLinearMap m,
      Function.Injective F := by
  let : FiniteDimensional ℝ (eigenspace T₂.toLinearMap m) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hc₂ m hm
  let F := (eigenspace T₂.toLinearMap m).orthogonalProjectionOnto.toLinearMap.comp
    (d₁.toLinearMap.comp L)
  refine ⟨F, (LinearMap.ker_eq_bot).mp ?_⟩
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply Subtype.ext
  by_cases hf0 : (f : H₁) = 0
  · exact hf0
  have hmpos := hpos₁ m hm f f.property hf0
  have hnull : T₂ (d₁ (L f)) = 0 := by
    apply (ContinuousLinearMap.apply_eq_zero_iff_orthogonal_nonzero_eigenspaces T₂ hc₂ hs₂ _).mpr
    intro n hn v hv
    by_cases hv0 : v = 0
    · rw [hv0, inner_zero_right]
    have hnpos := hpos₂ n hn v hv hv0
    by_cases hnm : n = m
    · subst n
      have ho : d₁ (L f) ∈ (eigenspace T₂.toLinearMap m)ᗮ :=
        (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp hf
      exact (Submodule.mem_orthogonal' _ _).mp ho v hv
    obtain ⟨R, hR⟩ := hL₂ n hn
    let q := R ⟨v, hv⟩
    obtain ⟨hfirst, hsecond⟩ := hcross (L f) q
    rw [(hL f).1, (hR ⟨v, hv⟩).1] at hfirst
    rw [(hL f).2, (hR ⟨v, hv⟩).2, real_inner_smul_left, real_inner_smul_right,
      ← hfirst] at hsecond
    have hrate : -Real.log m / τ ≠ -Real.log n / τ := by
      intro heq
      have heq' := congrArg (fun r : ℝ => r * τ) heq
      simp only [div_mul_cancel₀ _ (ne_of_gt hτ)] at heq'
      exact hnm (Real.log_injOn_pos hmpos hnpos (neg_injective heq')).symm
    exact (mul_eq_zero.mp (show (-Real.log m / τ - -Real.log n / τ) *
      ⟪d₁ (L f), v⟫_ℝ = 0 by nlinarith [hsecond])).resolve_left (sub_ne_zero.mpr hrate)
  have hz := hdetect hmpos f hnull
  rwa [(hL f).1] at hz


open MeasureTheory FibreTransport in
private theorem eigenGraph_lift_submodule
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)
    {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
    {T A a β A' : ℝ} (S : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V)))
    (H : Volterra.ParametrixHyp μ Q R T A a β)
    (C : LeviHeat.CoreHyp μ H P QL R' RL S A')
    {τ m : ℝ} (hτ : τ ∈ Ioo 0 (T / 2)) (hτT : τ ∈ Ioo 0 T) (hm : m ≠ 0) :
    ∃ L : eigenspace (LeviL2.heatOp μ hP H hτT).toLinearMap m →ₗ[ℝ] S.topologicalClosure,
      ∀ f, LeviL2.toLpB hP μ (L f).val.1 = (f : Lp (Fib V) 2 μ) ∧
        (L f).val.2 = (-Real.log m / τ) • (L f).val.1 := by
  have hh := LeviL2.exists_eigenGraph_lift μ hP H C hτ hτT hm
  rw [Submodule.span_eq] at hh
  exact hh


open MeasureTheory FibreTransport in
private theorem eigenmap_of_graph_extensions
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P)
    {Q₁ R₁ QL₁ R'₁ RL₁ Q₂ R₂ QL₂ R'₂ RL₂ : ℝ → X → X → (V →L[ℝ] V)}
    {T₁ A₁ a₁ β₁ A'₁ T₂ A₂ a₂ β₂ A'₂ : ℝ}
    (S₁ S₂ : Submodule ℝ ((X →ᵇ V) × (X →ᵇ V)))
    (H₁ : Volterra.ParametrixHyp μ Q₁ R₁ T₁ A₁ a₁ β₁)
    (C₁ : LeviHeat.CoreHyp μ H₁ P QL₁ R'₁ RL₁ S₁ A'₁)
    (H₂ : Volterra.ParametrixHyp μ Q₂ R₂ T₂ A₂ a₂ β₂)
    (C₂ : LeviHeat.CoreHyp μ H₂ P QL₂ R'₂ RL₂ S₂ A'₂)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁/2)) (hτT₁ : τ ∈ Ioo 0 T₁)
    (hτ₂ : τ ∈ Ioo 0 (T₂/2)) (hτT₂ : τ ∈ Ioo 0 T₂)
    (D₁ : S₁.topologicalClosure →L[ℝ] Lp (Fib V) 2 μ)
    (D₂ : S₂.topologicalClosure →L[ℝ] Lp (Fib V) 2 μ)
    (hcross : ∀ p q, ⟪D₁ p, LeviL2.toLpB hP μ q.val.1⟫_ℝ =
        ⟪LeviL2.toLpB hP μ p.val.1, D₂ q⟫_ℝ ∧
      ⟪LeviL2.toLpB hP μ p.val.2, D₂ q⟫_ℝ = ⟪D₁ p, LeviL2.toLpB hP μ q.val.2⟫_ℝ)
    (hdetect : ∀ p : S₁.topologicalClosure, ∀ ell : ℝ, ell ≠ 0 →
      p.val.2 = ell • p.val.1 →
      (∀ q ∈ S₂, ⟪D₁ p, LeviL2.toLpB hP μ q.1⟫_ℝ = 0) → p.val.1 = 0) :
    ∀ m : ℝ, m ≠ 0 → m ≠ 1 →
      ∃ F : eigenspace (LeviL2.heatOp μ hP H₁ hτT₁).toLinearMap m →ₗ[ℝ]
        eigenspace (LeviL2.heatOp μ hP H₂ hτT₂).toLinearMap m, Function.Injective F := by
  let J := LeviL2.toLpB hP μ
  let a₁ := J.comp ((ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V)).comp S₁.topologicalClosure.subtypeL)
  let b₁ := J.comp ((ContinuousLinearMap.snd ℝ (X →ᵇ V) (X →ᵇ V)).comp S₁.topologicalClosure.subtypeL)
  let a₂ := J.comp ((ContinuousLinearMap.fst ℝ (X →ᵇ V) (X →ᵇ V)).comp S₂.topologicalClosure.subtypeL)
  let b₂ := J.comp ((ContinuousLinearMap.snd ℝ (X →ᵇ V) (X →ᵇ V)).comp S₂.topologicalClosure.subtypeL)
  intro m hm hm1
  obtain ⟨L,hL⟩ := eigenGraph_lift_submodule μ hP S₁ H₁ C₁ hτ₁ hτT₁ hm
  apply projected_eigenmap (LeviL2.heatOp μ hP H₁ hτT₁) (LeviL2.heatOp μ hP H₂ hτT₂)
    a₁ b₁ a₂ b₂ D₁ D₂
    (LeviL2.heatOp_isCompact μ hP H₂ hτT₂)
    (LeviL2.heatOp_isSelfAdjoint μ hP H₂ C₂ hτ₂ hτT₂).isSymmetric
    (fun n hn f hf hf0 => LeviMcKeanSinger.eigenvalue_pos μ hP H₁ C₁ hτ₁ hτT₁ hf0 hn
      (mem_eigenspace_iff.mp hf))
    (fun n hn f hf hf0 => LeviMcKeanSinger.eigenvalue_pos μ hP H₂ C₂ hτ₂ hτT₂ hf0 hn
      (mem_eigenspace_iff.mp hf)) hτ₁.1 hm L ?_ ?_ hcross ?_
  · intro f
    refine ⟨(hL f).1, ?_⟩
    change J (L f).val.2 = (-Real.log m / τ) • (f : Lp (Fib V) 2 μ)
    rw [(hL f).2, map_smul, (hL f).1]
  · intro n hn
    obtain ⟨R,hR⟩ := eigenGraph_lift_submodule μ hP S₂ H₂ C₂ hτ₂ hτT₂ hn
    refine ⟨R, fun f => ⟨(hR f).1, ?_⟩⟩
    change J (R f).val.2 = (-Real.log n / τ) • (f : Lp (Fib V) 2 μ)
    rw [(hR f).2, map_smul, (hR f).1]
  · intro hmpos f hf
    have hell : -Real.log m / τ ≠ 0 := div_ne_zero
      (neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hmpos hm1)) (ne_of_gt hτ₁.1)
    have hz := hdetect (L f) _ hell (hL f).2
      (LeviL2.inner_core_eq_zero_of_heatOp_eq_zero μ hP H₂ C₂ hτ₂ hτT₂ (D₁ (L f)) hf)
    change J (L f).val.1 = 0
    rw [hz,map_zero]

end IndexTheory

noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BoundedContinuousFunction InnerProductSpace
namespace IndexTheory.Collar

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4
local notation "Sections" => K →ᵇ Whitney.FormFibre4 W.n
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "μM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g
local notation "μK" => Measure.comap (Subtype.val : K → M) μM
private local instance : IsFiniteMeasure μK := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' μM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance
private local instance heatIntFinDimAlt (n k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin n)))).finiteDimensional_of_finite
private local instance heatIntFinDimFibre (n : ℕ) : FiniteDimensional ℝ (Whitney.FormFibre4 n) :=
  inferInstanceAs (FiniteDimensional ℝ ((EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ) ×
    (EuclideanSpace ℝ (Fin n) [⋀^Fin 1]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ) ×
      (EuclideanSpace ℝ (Fin n) [⋀^Fin 3]→L[ℝ] ℝ) × (EuclideanSpace ℝ (Fin n) [⋀^Fin 4]→L[ℝ] ℝ)))
local notation "hP" => posPairing_augPair W g (continuous_subtype_val : Continuous (Subtype.val : K → M))
local notation "J" => LeviL2.toLpB hP μK
local notation "H" => Lp (FibreTransport.Fib (Whitney.FormFibre4 W.n)) 2 μK

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ z t, t ∈ Ioo (-ε) ε → (c (z, t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {U : Set (Y × ℝ)} (hU : IsOpen U)
  (hboundary : ∀ y, (y, 0) ∈ U) (hχU : ∀ p ∈ U, χ p = 1)

private local instance : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) M

variable {Q₁ R₁ QL₁ R'₁ RL₁ Q₂ R₂ QL₂ R'₂ RL₂ :
    ℝ → K → K → (Whitney.FormFibre4 W.n →L[ℝ] Whitney.FormFibre4 W.n)}
  {T₁ A₁ a₁ β₁ A'₁ T₂ A₂ a₂ β₂ A'₂ : ℝ}

include hε hsrc hside hfr hc hχV hU hboundary hχU in
/-- The actual complementary squared APS graph cores give injective maps between every
nonzero, nonfixed pair of heat eigenspaces. Auxiliary Whitney directions cause no density
assumption: the Dirac image is projected onto the matching target eigenspace. -/
theorem heatIntertwiners_apsCores
    (H₁ : Volterra.ParametrixHyp μK Q₁ R₁ T₁ A₁ a₁ β₁)
    (C₁ : LeviHeat.CoreHyp μK H₁ (fun x : K => augPair W g x) QL₁ R'₁ RL₁ (((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)).map (squaredSignatureGraph W K g o)) A'₁)
    (H₂ : Volterra.ParametrixHyp μK Q₂ R₂ T₂ A₂ a₂ β₂)
    (C₂ : LeviHeat.CoreHyp μK H₂ (fun x : K => augPair W g x) QL₂ R'₂ RL₂ (((signatureComplex4 g o).minus ⊓ apsSquaredDomain h oY c χ hχ (Iio 0)).map (squaredSignatureGraph W K g o)) A'₂)
    {τ : ℝ} (hτ₁ : τ ∈ Ioo 0 (T₁ / 2)) (hτT₁ : τ ∈ Ioo 0 T₁)
    (hτ₂ : τ ∈ Ioo 0 (T₂ / 2)) (hτT₂ : τ ∈ Ioo 0 T₂) :
    LeviMcKeanSinger.Intertwiners (LeviL2.heatOp μK hP H₁ hτT₁)
      (LeviL2.heatOp μK hP H₂ hτT₂) := by
  obtain ⟨Dplus, hDplus, _⟩ := exists_diracExtension_apsPlusCore W K g o h oY c
    hε hsrc hside hfr χ hχ hc hχV hU hboundary hχU
  obtain ⟨Dminus, hDminus, _⟩ := exists_diracExtension_apsMinusCore W K g o h oY c
    hε hsrc hside hfr χ hχ hc hχV hU hboundary hχU
  have hg := diracExtensions_green W K g o h oY c hε hsrc hside hfr χ hχ
    hc hχV hU hboundary hχU Dplus Dminus hDplus hDminus
  constructor
  · exact eigenmap_of_graph_extensions μK hP _ _ H₁ C₁ H₂ C₂ hτ₁ hτT₁ hτ₂ hτT₂
      Dplus Dminus hg (fun p ell hell hp horth =>
        eq_zero_of_dirac_orthogonal_apsMinusCore W K g o h oY c hε hsrc hside hfr χ hχ
          hc hχV hU hboundary hχU Dplus Dminus hDplus hDminus p hell hp horth)
  · apply eigenmap_of_graph_extensions μK hP _ _ H₂ C₂ H₁ C₁ hτ₂ hτT₂ hτ₁ hτT₁
      Dminus Dplus ?_ (fun p ell hell hp horth =>
        eq_zero_of_dirac_orthogonal_apsPlusCore W K g o h oY c hε hsrc hside hfr χ hχ
          hc hχV hU hboundary hχU Dplus Dminus hDplus hDminus p hell hp horth)
    intro p q
    obtain ⟨hg1,hg2⟩ := hg q p
    constructor
    · exact (real_inner_comm _ _).trans (hg1.symm.trans (real_inner_comm _ _))
    · exact (real_inner_comm _ _).trans (hg2.symm.trans (real_inner_comm _ _))

end IndexTheory.Collar
