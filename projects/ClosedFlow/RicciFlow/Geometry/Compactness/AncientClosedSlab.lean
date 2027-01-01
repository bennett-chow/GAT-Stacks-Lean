/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.AncientCurvatureLimit
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Subsequence
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Flat
import DifferentialGeometry.Geometry.Metric.Pullback.LocalRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-!
# A closed slab of the same ancient pointed limit

The source metric families, limit manifold, ancient flow, and pointed maps
are unchanged. The two existing subsequences are composed. Convergence on
a small exhaustion domain is restricted from a larger domain whose time
window covers the requested slab. Earlier completeness is produced from
radius-independent source bounds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Pseudolocality.Compactness
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Geometry.Compactness

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Package any positive closed backward slab of the given ancient limit
using the same manifold, flow and actual pointed maps. The source curvature
coefficient may depend on the time slab but is selected before spatial
radii; it produces all earlier-slice completeness required by the output.
This constructor does not assert that every original source index already
admits the requested time slab. -/
def closedPointedFlowLimitOfAncientConvergence
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (hf : StrictMono f) (F : PointedRiemannianConvergenceMaps X P f)
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hcomplete : MetricComplete P) (hconn : ConnectedSpace P.M)
    (htarget : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      riemannianClosedBallOf (X.obj (f i)).metric (X.obj (f i)).basepoint R ⊆ F.target i)
    (V : ℕ → Opens P.M) (N : ℕ → ℕ)
    (hV : ∀ k, (V k : Set P.M) =
      riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2))
    (hsrc : ∀ k i, N k ≤ i → (V k : Set P.M) ⊆ F.source i)
    (g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M)
    (W : ∀ (_ : ℕ) (i : ℕ), Opens (X.obj i).M)
    (φ : ∀ k i, N k ≤ i → V k → W k (f i))
    (hφ : ∀ k i (hi : N k ≤ i), IsLocalDiffeomorph I I ∞ (φ k i hi))
    (hmap : ∀ k i (hi : N k ≤ i) (z : V k),
      (φ k i hi z : (X.obj (f i)).M) = F.map i z)
    (G : ℝ → SmoothRiemannianMetric I P.M) (hG0 : G 0 = P.metric)
    (hGsol : IsSolutionOn ({ base.metric := G } :
      SolutionOn (I := I) (M := P.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    (hconv : ∀ k (A : Set (V k)), IsCompact A → ∀ p : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ i0 : ℕ, ∀ i ≥ i0, ∃ hi : N k ≤ ψ i,
        ∀ t ∈ Icc (-((k + 1 : ℕ) : ℝ)) 0,
          metricDerivNormSupOn A p
            (localPullMetric ((g (f (ψ i)) t).restrictOpen (W k (f (ψ i))))
              (φ k (ψ i) hi) (hφ k (ψ i) hi))
            ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) < ε)
    (hbound : ∀ S : ℝ, 0 < S → ∃ B : ℝ, 0 ≤ B ∧
      ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, ∀ t ∈ Icc (-S) 0,
        ∀ x ∈ riemannianClosedBallOf (X.obj i).metric (X.obj i).basepoint R,
          curvDerivNorm 0 (g i t) x ≤ B)
    (T : ℝ) (hT : 0 < T) : ClosedPointedFlowLimit X g T hT := by
  let : ConnectedSpace P.M := hconn
  let F' := F.compSubseq ψ hψ
  have hcanonical' (i : ℕ) : (C.compSubseq ψ hψ).domain i =
      CanonicalMetricCompactness.canonicalSourceData F' i := by
    change MetricSourceData.compSubseq ψ hψ i (C.domain (ψ i)) = _
    rw [hcanonical]
    rfl
  have hmono : Monotone V := by
    intro k l hkl x hx
    change x ∈ (V k : Set P.M) at hx
    change x ∈ (V l : Set P.M)
    rw [hV] at hx ⊢
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by gcongr))
  have hcover (x : P.M) : ∃ k, x ∈ V k := by
    have hne := riemannianEDistOf_ne_top P.metric P.basepoint x
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * (riemannianEDistOf P.metric P.basepoint x).toReal)
    refine ⟨k, ?_⟩
    change x ∈ (V k : Set P.M)
    rw [hV]
    apply (ENNReal.lt_ofReal_iff_toReal_lt hne).mpr
    push_cast
    linarith
  let α : ∀ k i, N k ≤ i → V k → (X.obj (f i)).M :=
    fun k i hi => Subtype.val ∘ φ k i hi
  have hα (k i : ℕ) (hi : N k ≤ i) : IsLocalDiffeomorph I I ∞ (α k i hi) :=
    isLocalDiffeomorph_comp (isLocalDiffeomorph_subtype_val (W k (f i))) (hφ k i hi)
  have hpull (k i : ℕ) (hi : N k ≤ i) (t : ℝ) :
      localPullMetric ((g (f i) t).restrictOpen (W k (f i))) (φ k i hi) (hφ k i hi) =
        localPullMetric (g (f i) t) (α k i hi) (hα k i hi) := by
    rw [← localPullMetric_subtype_val]
    exact localPullMetric_comp _ _ _ _ _ _
  let α' : ∀ k i, N k ≤ i → V k → (X.obj ((f ∘ ψ) i)).M :=
    fun k i hi => α k (ψ i) (hi.trans (hψ.id_le i))
  have hα' (k i : ℕ) (hi : N k ≤ i) : IsLocalDiffeomorph I I ∞ (α' k i hi) :=
    hα k (ψ i) (hi.trans (hψ.id_le i))
  have hGcomplete : ∀ t : ℝ, t ≤ 0 → RiemannianMetricComplete (G t) := by
    apply (curvature_bounds_and_complete_of_ancient_pointed_flow_convergence
      hf F C hcanonical hcomplete hconn V N hV W
      (fun k i s => (g i s).restrictOpen (W k i)) G φ hφ hmap hψ
      (fun k A hA ε hε => hconv k A hA 2 ε hε) hG0 hGsol ?_).2
    intro S hS
    obtain ⟨B, hB, hb⟩ := hbound S hS
    refine ⟨B, hB, fun k => ?_⟩
    filter_upwards [hb ((k + 1 : ℕ) : ℝ) (by positivity)] with i hi
    intro t ht x hx
    simpa only [curvDerivNorm_restrictOpen] using hi t ht x hx
  refine
    { subseq := f ∘ ψ
      strictMono := hf.comp hψ
      space := P
      maps := F'
      metricConvergence := C.compSubseq ψ hψ
      canonical := hcanonical'
      complete := hcomplete
      connected := hconn
      captures := fun R hR => hψ.tendsto_atTop.eventually (htarget R hR)
      domain := V
      tail := N
      domain_eq_ball := hV
      monotone := hmono
      covers := hcover
      in_source := fun k i hi => hsrc k (ψ i) (hi.trans (hψ.id_le i))
      localMap := α'
      localDiffeomorph := hα'
      localMap_eq := fun k i hi z => hmap k (ψ i) (hi.trans (hψ.id_le i)) z
      flow := G
      terminal := hG0
      solution := isSolutionOn_timeRestrict hGsol (fun _ ht => ht.2) (fun _ ht => ht.2)
      slice_complete := fun t ht => hGcomplete t ht.2
      converges := ?_ }
  intro k A hA p ε hε
  obtain ⟨l, hl⟩ := exists_nat_ge (max (k : ℝ) T)
  have hkl : k ≤ l := by exact_mod_cast (le_max_left (k : ℝ) T).trans hl
  have hTl : T ≤ ((l + 1 : ℕ) : ℝ) := by
    have hh := (le_max_right (k : ℝ) T).trans hl
    push_cast
    linarith
  have hVkVl : V k ≤ V l := hmono hkl
  let : SigmaCompactSpace (V l) := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (V l).isOpen)
  have hAi : IsCompact (Opens.inclusion hVkVl '' A) :=
    hA.image (contMDiff_inclusion (I := I) (n := ∞) hVkVl).continuous
  obtain ⟨i0, hi0⟩ := hconv l (Opens.inclusion hVkVl '' A) hAi p (ε / 2) (by positivity)
  refine ⟨max i0 (N k), fun i hi => ?_⟩
  obtain ⟨hNl, hb⟩ := hi0 i ((le_max_left _ _).trans hi)
  have hNk : N k ≤ i := (le_max_right _ _).trans hi
  refine ⟨hNk, fun t ht => ?_⟩
  have hh := hb t ⟨by linarith [ht.1], ht.2⟩
  rw [hpull] at hh
  have hmaps : α' k i hNk = α l (ψ i) hNl ∘ Opens.inclusion hVkVl := by
    funext x
    exact (hmap k (ψ i) (hNk.trans (hψ.id_le i)) x).trans
      (hmap l (ψ i) hNl (Opens.inclusion hVkVl x)).symm
  have hrestrict := localPullMetric_restrictOpenOfSubset_eq (g (f (ψ i)) t)
    hVkVl (α l (ψ i) hNl) (hα l (ψ i) hNl) (α' k i hNk) (hα' k i hNk) hmaps
  apply lt_of_le_of_lt (metricDerivNormSupOn_le_of_forall A p _ _ _
    (ε / 2) (by positivity) ?_) (by linarith)
  intro q hq x hx
  have heq : metricDerivNorm q
      (localPullMetric (g ((f ∘ ψ) i) t) (α' k i hNk) (hα' k i hNk))
      ((G t).restrictOpen (V k)) (P.metric.restrictOpen (V k)) x =
      metricDerivNorm q
        (localPullMetric (g (f (ψ i)) t) (α l (ψ i) hNl) (hα l (ψ i) hNl))
        ((G t).restrictOpen (V l)) (P.metric.restrictOpen (V l))
        (Opens.inclusion hVkVl x) := by
    dsimp only [Function.comp_apply]
    rw [← hrestrict, ← SmoothRiemannianMetric.restrictOpen_flat (G t) hVkVl,
      ← SmoothRiemannianMetric.restrictOpen_flat P.metric hVkVl]
    exact metricDerivNorm_flat hVkVl _ _ _ q x
  rw [heq]
  exact (derivNorm_le_sup hAi hq _ _ _ ⟨x, hx, rfl⟩).trans hh.le

end RicciFlow.Geometry.Compactness
