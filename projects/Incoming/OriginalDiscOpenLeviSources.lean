/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLevi
import OriginalDiscOpenRowsSources

/-! # A proper logarithm on the exact nested open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [CompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

/-- A projective logarithm of bounded chart cost gives one
proper smooth exhaustion on the same twice restricted carrier. -/
def nativeDiscOpenPoleContract (h : SmoothRiemannianMetric II M) : Prop :=
  CanonicalKahlerPotential.IsKahler h →
  ∀ (c : M → OpenPartialHomeomorph M E) (U : M → Set E) (F : M → E → ℝ),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    (∀ p, ∀ z ∈ U p, ContDiffAt ℝ ∞ (F p) z) →
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : TopologicalSpace.Opens M) (W : TopologicalSpace.Opens Ω),
      Nonempty W →
      let j := fun x : W => (x.val.val : M)
      let G := (h.restrictOpen Ω).restrictOpen W
      ∀ l : M → ℝ, (∀ z : ℝ, IsCompact {x : M | x ∈ range j ∧ z ≤ l x}) →
        (∀ x : W, l (j x) ≤ 0) →
        (∀ p, ∀ z ∈ U p, (c p).symm z ∈ range j →
          ContDiffAt ℝ ∞ (l ∘ (c p).symm) z ∧
          ∀ w, 0 ≤ nativeDiscLevi (F p) z w + nativeDiscLevi (l ∘ (c p).symm) z w) →
        ∃ L : C^∞⟮II, W; ℝ⟯, (∀ x, L x = 1 - l (j x) / 2) ∧
          (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
          IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • canonicalFundamentalForm G)

open private dd_invariant from RicciFlow.Geometry.Flow.RicciFlow.NativeLeviCutoffs
open private hermitian_reference from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalTraceMass
open private kahler_open from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
open private restricted_atlas from OriginalDiscPullbackMetricSources
open private open_reference_pull from RicciFlow.Geometry.Flow.RicciFlow.NativeOpenReference

omit [CompactSpace M] in
private lemma drop_germ (Ω : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II M)
    (C : ℝ) (f : C^∞⟮II, M; ℝ⟯)
    (hb : IsSemipositive11 (C • canonicalFundamentalForm h - manifoldDdc J f f.contMDiff)) :
    let v : C^∞⟮II, Ω; ℝ⟯ :=
      ⟨⇑f ∘ (Subtype.val : Ω → M), f.contMDiff.comp contMDiff_subtype_val⟩
    IsSemipositive11
      (C • canonicalFundamentalForm (h.restrictOpen Ω) - manifoldDdc J v v.contMDiff) := by
  have hp := open_reference_pull (j := (Subtype.val : Ω → M)) contMDiff_subtype_val
    (canonicalFundamentalForm h) (manifoldDdc J f f.contMDiff) C hb
  dsimp only at hp
  rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
    LocalPotentialEnergyConvergence.manifoldDdc_pullback_subtypeVal] at hp
  exact hp

omit [CompactSpace M] in
private lemma pole_translate (h : SmoothRiemannianMetric II M)
    (hh : CanonicalKahlerPotential.IsKahler h) (C : ℝ) (b : M → ℝ)
    (P : C^∞⟮II, M; ℝ⟯) (he : ∀ x, P x = (1 - 1 / 2) * b x)
    (hk : ∀ z : ℝ, IsCompact {x | z ≤ P x}) (hn : ∀ x, P x ≤ 0)
    (hd : ∀ x, ∀ v : TangentSpace II x, let e := ![v, J x v]
      0 ≤ (C • canonicalFundamentalForm h) x e + 1 * (0 : Form E M 2) x e +
        manifoldDdc J P P.contMDiff x e) :
    ∃ L : C^∞⟮II, M; ℝ⟯, (∀ x, L x = 1 - b x / 2) ∧
      (∀ x, 1 ≤ L x) ∧ (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
      IsSemipositive11 (manifoldDdc J (-L) (-L).contMDiff + C • canonicalFundamentalForm h) := by
  let A : C^∞⟮II, M; ℝ⟯ := P + ⟨fun _ => -1, contMDiff_const⟩
  let L := -A
  have hv (x) : L x = 1 - P x := by change -(P x + -1) = _; ring
  refine ⟨L, fun x => by rw [hv, he]; ring, ?_, ?_, ?_⟩
  · intro x
    rw [hv]
    linarith only [hn x]
  · intro z
    have hu : {x | L x ≤ z} = {x | 1 - z ≤ P x} := by
      ext x
      change L x ≤ z ↔ 1 - z ≤ P x
      rw [hv, sub_le_comm]
    rw [hu]
    exact hk _
  have heq := congrArg (fun u : C^∞⟮II, M; ℝ⟯ => manifoldDdc J u u.contMDiff) (neg_neg A)
  have ha : manifoldDdc J A A.contMDiff = manifoldDdc J P P.contMDiff := by
    have h₁ := manifoldDdc_add J P.contMDiff (contMDiff_const (c := -1)) A.contMDiff
    rw [manifoldDdc_const, add_zero] at h₁
    exact h₁
  rw [show manifoldDdc J (-L) (-L).contMDiff = manifoldDdc J P P.contMDiff from heq.trans ha]
  constructor
  · intro x v w
    exact congrArg₂ (· + ·) (dd_invariant h hh P x v w)
      (congrArg (C * ·) ((hermitian_reference h hh.1).1 x v w))
  intro x v
  let e := ![v, J x v]
  have ht : 0 ≤ C * canonicalFundamentalForm h x e + 1 * 0 +
      manifoldDdc J P P.contMDiff x e := hd x v
  change 0 ≤ manifoldDdc J P P.contMDiff x e + C * canonicalFundamentalForm h x e
  linarith only [ht]

/-- Pull down both the local comparison and its controlling smooth
representative. The reference metric is restricted in the same order. -/
theorem native_disc_open_pole (h : SmoothRiemannianMetric II M) :
    nativeDiscOpenPoleContract h := by
  intro hh c U F hc hu hf
  obtain ⟨C, hC, hsel⟩ := native_disc_open_levi h hh c U F hc hu hf
  refine ⟨C, hC, ?_⟩
  intro Ω W hn j G l hk hneg hloc
  have hG := kahler_open _ (kahler_open h hh Ω) W
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  have hK (z : ℝ) : IsCompact {x : W | z ≤ l (j x)} := by
    have he : j '' {x : W | z ≤ l (j x)} = {y | y ∈ range j ∧ z ≤ l y} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, hx⟩
      rintro ⟨⟨x, rfl⟩, hx⟩
      exact ⟨x, hx, rfl⟩
    rw [hj.isCompact_iff, he]
    exact hk z
  let A := C • canonicalFundamentalForm G
  have ht (x : W) (u : TangentSpace II x) :
      0 ≤ A x ![u, J x u] + 2 * (0 : Form E W 2) x ![u, J x u] :=
    add_nonneg (mul_nonneg hC.le ((hermitian_reference G hG.1).2 x u))
      (mul_nonneg (by norm_num) le_rfl)
  suffices hw : ∀ x : W, ∃ (d : OpenPartialHomeomorph W E) (z : E) (r : E → ℝ),
      d ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ W ∧ z ∈ d.target ∧ d.symm z = x ∧
      r =ᶠ[𝓝 z] (l ∘ j) ∘ d.symm ∧ ContDiffAt ℝ ∞ r z ∧
      ∀ w, let u := mfderiv II II d.symm z w
        0 ≤ A (d.symm z) ![u, J (d.symm z) u] + nativeDiscLevi r z w by
    obtain ⟨P, he, hp, hpn, hd⟩ :=
      native_disc_clock_pole A 0 2 (l ∘ j) hK hneg ht hw 1 (by constructor <;> norm_num)
    exact pole_translate G hG C (l ∘ j) P he hp hpn hd
  intro x
  obtain ⟨p, f, hx, hxU, he, hb⟩ := hsel (j x)
  have hn₀ : Nonempty Ω := ⟨x.val⟩
  let S := (c p).subtypeRestr hn₀
  let T := S.subtypeRestr hn
  have hT := restricted_atlas W hn S (restricted_atlas Ω hn₀ (c p) (hc p))
  have hs : x.val ∈ S.source := by
    rw [show S.source = Subtype.val ⁻¹' (c p).source from (c p).subtypeRestr_source hn₀]
    exact hx
  have hxT : x ∈ T.source := by
    rw [show T.source = Subtype.val ⁻¹' S.source from S.subtypeRestr_source hn]
    exact hs
  let z := T x
  have hz : z ∈ T.target := T.map_source hxT
  have hag : j ∘ T.symm =ᶠ[𝓝 z] (c p).symm := by
    filter_upwards [T.open_target.mem_nhds hz] with y hy
    exact (congrArg (Subtype.val : Ω → M) (S.subtypeRestr_symm_apply hn hy)).trans
      ((c p).subtypeRestr_symm_apply hn₀ (S.subtypeRestr_target_subset hn hy))
  have hl := hloc p z hxU ⟨T.symm z, hag.eq_of_nhds⟩
  refine ⟨T, z, l ∘ (c p).symm, hT, hz, T.left_inv hxT, hag.symm.fun_comp l, hl.1, ?_⟩
  let f₁ : C^∞⟮II, Ω; ℝ⟯ :=
    ⟨⇑f ∘ (Subtype.val : Ω → M), f.contMDiff.comp contMDiff_subtype_val⟩
  let f₂ : C^∞⟮II, W; ℝ⟯ :=
    ⟨⇑f₁ ∘ (Subtype.val : W → Ω), f₁.contMDiff.comp contMDiff_subtype_val⟩
  have hbound : IsSemipositive11 (C • canonicalFundamentalForm G -
      manifoldDdc J f₂ f₂.contMDiff) :=
    drop_germ W _ C f₁ (drop_germ Ω h C f hb)
  have heq : F p =ᶠ[𝓝 z] (⇑f₂ ∘ T.symm) := he.trans (hag.symm.fun_comp ⇑f)
  intro w u
  let e := ![u, J (T.symm z) u]
  have hv := (native_disc_intrinsic_levi f₂ T.symm z (F p)
    (contMDiffAt_symm_of_mem_maximalAtlas hT hz) heq).2 w
  have hb' := hbound.2 (T.symm z) u
  rw [sub_eq_add_neg] at hb'
  change 0 ≤ C * canonicalFundamentalForm G (T.symm z) e +
    (-1) * manifoldDdc J f₂ f₂.contMDiff (T.symm z) e at hb'
  change nativeDiscLevi (F p) z w = manifoldDdc J f₂ f₂.contMDiff (T.symm z) e at hv
  change 0 ≤ C * canonicalFundamentalForm G (T.symm z) e +
    nativeDiscLevi (l ∘ (c p).symm) z w
  linarith only [hb', hv, hl.2 w]

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_open_pole))

end DifferentialGeometry.PDE.RicciFlow
end
