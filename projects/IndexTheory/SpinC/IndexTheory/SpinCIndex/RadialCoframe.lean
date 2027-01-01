import IndexTheory.SpinCIndex.RadialTransportCoherence

/-!
# Constructed radial coframes on the original chart

Construct the time-one complex unitary coframe from the SAME radial transport,
the prescribed center frame and the actual inverse chart. Prove its endpoint
formula, prescribed center value, and local inverse-frame smoothness jointly
in base point and model vector. Totalization outside the chart has no smoothness
claim. Original chiral consumers additionally derive the smooth forward map
from the original metric and the actual radial gauge from coherent transport.

The full graded frame/jet and compact-center family assemblies remain separate
geometric obligations. No index is defined or evaluated by this module.
-/

noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex

variable {M F D : Type*} {V : M → Type*}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The unitary identification induced by an actual equality of base points. -/
def fiberEqUnitary {x y : M} (h : x = y) : V x ≃ₗᵢ[ℂ] V y := by
  cases h
  exact LinearIsometryEquiv.refl ℂ (V x)

@[simp]
theorem fiberEqUnitary_apply_heq {x y : M} (h : x = y) (v : V x) :
    HEq (fiberEqUnitary (V := V) h v) v := by
  cases h
  rfl

@[simp]
theorem fiberEqUnitary_symm {x y : M} (h : x = y) :
    (fiberEqUnitary (V := V) h).symm = fiberEqUnitary h.symm := by
  cases h
  rfl

/-- Complex unitary packaging of the SAME real equivalence and its inverse. -/
def complexUnitaryOfRealEquiv {x y : M} (P : V x ≃L[ℝ] V y)
    (hc : ∀ c : ℂ, ∀ v, P (c • v) = c • P v)
    (hh : ∀ v w, inner ℂ (P v) (P w) = inner ℂ v w) : V x ≃ₗᵢ[ℂ] V y where
  __ := P.toEquiv
  map_add' := P.map_add
  map_smul' := hc
  norm_map' := by
    intro v
    change ‖P v‖ = ‖v‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ), hh]

variable [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- The time-one coframe is constructed using the prescribed original center
frame, the SAME actual transport, and only proved equal base fibers. -/
def radialEndpointCoframe (U : Set D) {Φ : D → M}
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (p : U) : V (Φ (p : D)) ≃ₗᵢ[ℂ] F :=
  (fiberEqUnitary (by rw [one_smul] : Φ (p : D) = Φ ((1 : ℝ) • (p : D)))).trans
    ((complexUnitaryOfRealEquiv (T 1 p) (hc p) (hh p)).symm.trans
      ((fiberEqUnitary (by rw [zero_smul] : Φ ((0 : ℝ) • (p : D)) = Φ 0)).trans q₀))

theorem radialEndpointCoframe_symm_heq (U : Set D) {Φ : D → M}
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (p : U) (ξ : F) :
    HEq ((radialEndpointCoframe U q₀ T hc hh p).symm ξ)
      (T 1 p (fiberEqUnitary (V := V) (by rw [zero_smul] : Φ 0 = Φ ((0 : ℝ) • (p : D)))
        (q₀.symm ξ))) := by
  simp only [radialEndpointCoframe, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, fiberEqUnitary_symm]
  exact fiberEqUnitary_apply_heq _ _

/-- Totalize an actual chart coframe by any pointwise unitary coframe outside
its domain. No smoothness outside that domain is claimed or required. -/
def coframeOnChart (U : Set D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (qU : ∀ p : U, V (Φ (p : D)) ≃ₗᵢ[ℂ] F)
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F) (y : M) : V y ≃ₗᵢ[ℂ] F := by
  classical
  exact if hy : y ∈ S then (fiberEqUnitary (hinv y hy).symm).trans (qU (Ψ y))
    else qoutside y

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem coframeOnChart_symm_heq (U : Set D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (qU : ∀ p : U, V (Φ (p : D)) ≃ₗᵢ[ℂ] F)
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)
    (p : U) (hp : Φ (p : D) ∈ S) (hΨ : Ψ (Φ (p : D)) = p) (ξ : F) :
    HEq ((coframeOnChart U S Ψ hinv qU qoutside (Φ (p : D))).symm ξ)
      ((qU p).symm ξ) := by
  classical
  simp only [coframeOnChart, dite_eq_left hp, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, fiberEqUnitary_symm]
  have hq (r s : U) (hrs : r = s) : HEq ((qU r).symm ξ) ((qU s).symm ξ) := by
    cases hrs
    rfl
  exact (fiberEqUnitary_apply_heq _ _).trans (hq _ _ hΨ)

/-- The actual time-one radial coframe on a chart, with an explicitly harmless
pointwise unitary totalization outside the chart. -/
def radialCoframeOnChart (U : Set D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F) : ∀ y, V y ≃ₗᵢ[ℂ] F :=
  coframeOnChart U S Ψ hinv (radialEndpointCoframe U q₀ T hc hh) qoutside

/-- The constructed coframe has the required endpoint values for any explicit
source-fiber representation of the prescribed center vector. -/
theorem radialCoframeOnChart_endpoint_heq (U : Set D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)
    (p : U) (hp : Φ (p : D) ∈ S) (hΨ : Ψ (Φ (p : D)) = p) (ξ : F)
    (η : V (Φ ((0 : ℝ) • (p : D)))) (hη : HEq η (q₀.symm ξ)) :
    HEq ((radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside (Φ (p : D))).symm ξ)
      (T 1 p η) := by
  have h₁ := coframeOnChart_symm_heq U S Ψ hinv (radialEndpointCoframe U q₀ T hc hh)
    qoutside p hp hΨ ξ
  have h₂ := radialEndpointCoframe_symm_heq U q₀ T hc hh p ξ
  have hinit : fiberEqUnitary (V := V)
      (by rw [zero_smul] : Φ 0 = Φ ((0 : ℝ) • (p : D))) (q₀.symm ξ) = η :=
    eq_of_heq ((fiberEqUnitary_apply_heq _ _).trans hη.symm)
  exact h₁.trans (h₂.trans (heq_of_eq (congrArg (T 1 p) hinit)))

/-- Central-ray identity retains the prescribed original center frame. -/
theorem radialCoframeOnChart_center_symm (U : Set D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F) (h₀ : (0 : D) ∈ U)
    (hp : Φ 0 ∈ S) (hΨ : Ψ (Φ 0) = ⟨0, h₀⟩)
    (hcenter : ∀ v : V (Φ ((0 : ℝ) • (0 : D))), HEq (T 1 ⟨0, h₀⟩ v) v)
    (ξ : F) : (radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside (Φ 0)).symm ξ =
      q₀.symm ξ := by
  let η : V (Φ ((0 : ℝ) • (0 : D))) :=
    fiberEqUnitary (by rw [zero_smul] : Φ 0 = Φ ((0 : ℝ) • (0 : D))) (q₀.symm ξ)
  have hη : HEq η (q₀.symm ξ) := fiberEqUnitary_apply_heq _ _
  have h := radialCoframeOnChart_endpoint_heq U S Ψ hinv q₀ T hc hh qoutside
    ⟨0, h₀⟩ hp hΨ ξ η hη
  exact eq_of_heq (h.trans ((hcenter η).trans hη))

section Smooth
private local instance : ∀ x, InnerProductSpace ℝ (V x) :=
  fun x => InnerProductSpace.rclikeToReal ℂ (V x)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- The CONSTRUCTED chart coframe has locally smooth inverse-frame sections.
The actual time-one endpoint formula is proved, not supplied as a premise. -/
theorem radialCoframeOnChart_contMDiffOn_symm
    (U : TopologicalSpace.Opens D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (hmap : ∀ p : U, Φ (p : D) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : D)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, D) ∞ Ψ S)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) (ξ : F) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun y => (⟨y, (radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside y).symm ξ⟩ :
        TotalSpace F V)) S := by
  apply contMDiffOn_radial_endpoint_section U T hTf e he (q₀.symm ξ) Ψ hΨ hinv
  intro p
  exact radialCoframeOnChart_endpoint_heq U S Ψ hinv q₀ T hc hh qoutside
    p (hmap p) (hleft p) ξ _ (initialVector_in_radial_source_heq e he (p : D) (q₀.symm ξ))

/-- Joint local smoothness in BOTH the original base point and frame vector
for the constructed inverse coframe; no pointwise-to-joint inference is used. -/
theorem radialCoframeOnChart_contMDiffOn_symm_joint
    (U : TopologicalSpace.Opens D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (hmap : ∀ p : U, Φ (p : D) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : D)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, D) ∞ Ψ S)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) :
    ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M × F =>
        (⟨z.1, (radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside z.1).symm z.2⟩ :
          TotalSpace F V)) (S ×ˢ univ) := by
  let B : F →L[ℝ] F := (e.continuousLinearMapAt ℝ (Φ 0)).comp
    (q₀.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ)
  have hΨfst : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, D) ∞
      (fun z : M × F => Ψ z.1) (S ×ˢ univ) :=
    hΨ.comp contMDiffOn_fst (fun z hz => hz.1)
  have hB : ContMDiffOn (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun z : M × F => B z.2) (S ×ˢ univ) :=
    (B.contDiff.contMDiff.comp contMDiff_snd).contMDiffOn
  have harg : ContMDiffOn (I.prod 𝓘(ℝ, F))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) ∞
      (fun z : M × F => (((1 : ℝ), Ψ z.1), B z.2)) (S ×ˢ univ) :=
    (contMDiffOn_const.prodMk hΨfst).prodMk hB
  have h := (hTf e).comp harg (by
    intro z _
    constructor
    · constructor <;> norm_num
    · simpa only [zero_smul] using he)
  apply h.congr
  intro z hz
  apply TotalSpace.ext
  · change z.1 = Φ ((1 : ℝ) • (Ψ z.1 : D))
    simpa only [one_smul] using (hinv z.1 hz.1).symm
  · have hbase (x y : M) (hxy : x = y) :
        HEq ((radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside x).symm z.2)
          ((radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside y).symm z.2) := by
      cases hxy
      rfl
    have hept := radialCoframeOnChart_endpoint_heq U S Ψ hinv q₀ T hc hh qoutside
      (Ψ z.1) (hmap (Ψ z.1)) (hleft (Ψ z.1)) z.2 _
      (initialVector_in_radial_source_heq e he (Ψ z.1 : D) (q₀.symm z.2))
    exact (hbase _ _ (hinv z.1 hz.1).symm).trans hept

/-- Construct an actual unitary coframe with the required endpoint formula,
joint inverse-frame smoothness, retaining the prescribed source frame. -/
theorem exists_radialCoframeOnChart
    (U : TopologicalSpace.Opens D) {Φ : D → M} (S : Set M)
    (Ψ : M → U) (hinv : ∀ y ∈ S, Φ (Ψ y : D) = y)
    (hmap : ∀ p : U, Φ (p : D) ∈ S) (hleft : ∀ p : U, Ψ (Φ (p : D)) = p)
    (hΨ : ContMDiffOn I 𝓘(ℝ, D) ∞ Ψ S)
    (q₀ : V (Φ 0) ≃ₗᵢ[ℂ] F)
    (T : ∀ t : ℝ, ∀ p : U, V (Φ ((0 : ℝ) • (p : D))) ≃L[ℝ] V (Φ (t • (p : D))))
    (hc : ∀ p : U, ∀ c : ℂ, ∀ v, T 1 p (c • v) = c • T 1 p v)
    (hh : ∀ p : U, ∀ v w, inner ℂ (T 1 p v) (T 1 p w) = inner ℂ v w)
    (hTf : ∀ (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M)),
      ∀ [MemTrivializationAtlas e],
      ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, D)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun q : (ℝ × U) × F =>
          (⟨Φ (q.1.1 • (q.1.2 : D)), T q.1.1 q.1.2
            (e.symmL ℝ (Φ ((0 : ℝ) • (q.1.2 : D))) q.2)⟩ : TotalSpace F V))
        {q | q.1.1 ∈ Icc 0 1 ∧ Φ ((0 : ℝ) • (q.1.2 : D)) ∈ e.baseSet})
    (qoutside : ∀ y, V y ≃ₗᵢ[ℂ] F)
    (e : Trivialization F (TotalSpace.proj : TotalSpace F V → M))
    [MemTrivializationAtlas e] (he : Φ 0 ∈ e.baseSet) :
    let η := fun (p : U) (ξ : F) =>
      e.symmL ℝ (Φ ((0 : ℝ) • (p : D))) (e.continuousLinearMapAt ℝ (Φ 0) (q₀.symm ξ))
    ∃ q : ∀ y, V y ≃ₗᵢ[ℂ] F,
      (∀ p : U, ∀ ξ : F, HEq ((q (Φ (p : D))).symm ξ) (T 1 p (η p ξ))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (S ×ˢ univ) := by
  dsimp only
  refine ⟨radialCoframeOnChart U S Ψ hinv q₀ T hc hh qoutside, ?_, ?_⟩
  · intro p ξ
    exact radialCoframeOnChart_endpoint_heq U S Ψ hinv q₀ T hc hh qoutside
      p (hmap p) (hleft p) ξ _ (initialVector_in_radial_source_heq e he (p : D) (q₀.symm ξ))
  · exact radialCoframeOnChart_contMDiffOn_symm_joint U S Ψ hinv hmap hleft hΨ
      q₀ T hc hh hTf qoutside e he

end Smooth

end IndexTheory.SpinCIndex
