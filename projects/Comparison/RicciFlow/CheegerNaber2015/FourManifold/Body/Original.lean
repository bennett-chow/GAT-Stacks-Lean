/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.Body.AllParameters
import RicciFlow.CheegerNaber2015.FourManifold.Body.Vitali

/-! The single finite collection of original body balls in Lemma 8.60. -/
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- One uniformly bounded family satisfies all three estimates of Lemma 8.60 at every
positive comparison parameter. The group in (8.61) models the actual marked ball there. -/
theorem exists_labeled_body_cover {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (r₀ : ℝ) (N : ℕ), 0 < r₀ ∧
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 *
      (v / (3^4 * Real.exp (Real.sqrt δ * 9)))) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 4) M g).real (riemannianBallOf g p 1) →
      ∃ m ≤ N, ∃ (x : Fin m → M) (i : Fin m → ℕ) (Q : Fin m → RoundSphereQuotient E 3),
        Function.Injective x ∧ (∀ k, x k ∈ riemannianBallOf g p 2 ∧ Q k ∈ models ∧
          r₀ < dyadicRadius (i k) ∧
          IsLabeledBodyCenter g hg δ (x k) (i k) (Q k)) ∧
        ∀ y ∈ riemannianBallOf g p 1, (∀ k, y ∉ riemannianBallOf g (x k) (dyadicRadius (i k))) →
          ENNReal.ofReal r₀ < harmonicRadius g y := by
  classical
  obtain ⟨models,J,c,hc,horders,H⟩ := exists_original_body_centers hv hδ
  let a := dyadicRadius J
  have ha : 0 < a := dyadicRadius_pos J
  let r₀ := min (a/2) (c*a/2)
  let q := Real.sqrt δ
  let D := hyperbolicRadialVolume q 3 (1+a/8) / hyperbolicRadialVolume q 3 (a/8/3)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hD : 0 ≤ D := div_nonneg (hyperbolicRadialVolume_pos hq (by positivity)).le
    (hyperbolicRadialVolume_pos hq (by positivity)).le
  refine ⟨models,r₀,⌈D^2⌉₊,lt_min (by positivity) (by positivity),horders,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  let A := riemannianBallOf g p 1
  choose i hi Q hQ x hmove hlabel hAnn using fun z : A => H M g hg p hRic hvol z z.property
  let r (z : M) := if hz : z ∈ A then dyadicRadius (i ⟨z,hz⟩) else 1
  have hrad (z : A) : r z = dyadicRadius (i z) := dite_eq_left z.property
  have hr z (hz : z ∈ A) : a ≤ r z ∧ r z ≤ 1 := by
    rw [show r z = _ from hrad ⟨z,hz⟩]
    exact ⟨dyadicRadius_antitone (hi _), dyadicRadius_antitone (Nat.zero_le _)⟩
  have hR : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q^2))) := by
    simpa [q,Real.sq_sqrt hδ.le,mul_neg] using
      ricciBoundedBelow_of_metricRicci_norm_le g (3*δ) hRic
  obtain ⟨T,_,hmesh,hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    hq zero_le_one (show 0 < a/8 by positivity) hR p
  have hN₀ : T.card ≤ ⌈D^2⌉₊ := by
    have h : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal D ^ 2 := by simpa only [D,finrank_euclideanSpace_fin]
      using hcard
    rw [← ENNReal.ofReal_pow hD,← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at h
    exact_mod_cast h.trans (Nat.le_ceil _)
  have hmem (z y : M) {s : ℝ} (hs : 0 < s) : y ∈ riemannianBallOf g z s ↔ dist y z < s := by
    change riemannianEDistOf g z y < ENNReal.ofReal s ↔ _
    rw [riemannianEDistOf_comm, ← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs.le]
    rfl
  have hT (z : M) (hz : z ∈ A) : ∃ t ∈ T, dist z t ≤ a/8 := by
    obtain ⟨t,ht,hd⟩ := hmesh z (show riemannianEDistOf g p z ≤ ENNReal.ofReal 1 from
      (show riemannianEDistOf g p z < ENNReal.ofReal 1 from hz).le)
    exact ⟨t,ht,(ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _)
      (by positivity)).mp hd⟩
  obtain ⟨S,hS,hN,hd,hcov⟩ := exists_finite_body_centers A r T ha hr hT
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (n := S.card) (by simp)).symm
  let z (k : Fin S.card) : A := ⟨e k,hS (e k).property⟩
  have hshift (u : A) : dist (x u) u.val ≤ dyadicRadius (i u)/8 := hmove u
  refine ⟨S.card,hN.trans hN₀,x ∘ z,i ∘ z,Q ∘ z,?_,?_,?_⟩
  · intro k l hkl
    by_contra hne
    have hn : (e k).val ≠ (e l).val := fun h => hne (e.injective (Subtype.ext h))
    have hmem' (j : Fin S.card) : x (z j) ∈ closedBall (e j).val (r (e j).val / 4) := by
      rw [mem_closedBall,show r (e j).val = _ from hrad (z j)]
      exact (hshift (z j)).trans (by linarith [dyadicRadius_pos (i (z j))])
    exact Set.disjoint_left.mp (hd (e k).property (e l).property hn) (hmem' k)
      (by rw [show x (z k) = x (z l) from hkl]; exact hmem' l)
  · intro k
    refine ⟨?_,hQ _,?_,hlabel _⟩
    · apply (hmem _ _ (by norm_num)).mpr
      have hd := hshift (z k)
      have near := (hmem p (z k).val zero_lt_one).mp (z k).property
      have hs : dyadicRadius (i (z k)) ≤ 1 := dyadicRadius_antitone (Nat.zero_le _)
      exact (dist_triangle (x (z k)) (z k).val p).trans_lt (by linarith)
    · exact ((min_le_left ..).trans_lt (half_lt_self ha)).trans_le (dyadicRadius_antitone (hi _))
  · intro y hy hout
    obtain ⟨u,hu,hyu⟩ := hcov y hy
    let k := e.symm ⟨u,hu⟩
    have he : (e k).val = u := congrArg Subtype.val (e.apply_symm_apply ⟨u,hu⟩)
    let z₀ := z k
    have hz : z₀.val = u := he
    have hr₁ : r u = dyadicRadius (i z₀) := hz ▸ hrad z₀
    have hfar : dyadicRadius (i z₀) ≤ dist y (x z₀) := le_of_not_gt fun h =>
      hout k ((hmem _ _ (dyadicRadius_pos _)).mpr h)
    have hlow : dyadicRadius (i z₀)/2 ≤ dist y z₀.val := by
      linarith [dist_triangle y z₀.val (x z₀),dist_comm z₀.val (x z₀),hshift z₀,
        dyadicRadius_pos (i z₀)]
    have hupp : dist y z₀.val ≤ 2 * dyadicRadius (i z₀) := by simpa only [hz,hr₁] using hyu.le
    have hreg := (hAnn z₀ y hlow hupp).trans (ellipticHarmonicRadius_le g (1/2) 2 y)
    have hlt : r₀ < c * dyadicRadius (i z₀) := (min_le_right ..).trans_lt ((half_lt_self
      (mul_pos hc ha)).trans_le (mul_le_mul_of_nonneg_left (dyadicRadius_antitone (hi z₀)) hc.le))
    exact ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hc (dyadicRadius_pos _))).mpr hlt).trans_le hreg

end DifferentialGeometry.FourManifold
