import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.DeepCenters
import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.DisplacedSeeds
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Noncollapse
import RicciFlow.CheegerNaber2015.FourManifold.Body.Original

/-! A single disjoint choice of original children in a bounded parent core. -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ E = 3+1) := ⟨by simp⟩

/-- A pointwise chosen center retains its original seed, its order label and the space between
the first good scale and its terminal scale. -/
structure DeepBodySeed {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ : ℝ) (a : M) where
  center : M
  index : ℕ
  model : RoundSphereQuotient.{0,0} E 3
  displacement : (riemannianEDistOf g center a).toReal ≤ δ / 256 * dyadicRadius index
  label : IsLabeledBodyCenter g hg δ center index model δ
  depth : ∀ β, IsGreatest {l : ℕ | Real.log (Nat.card model.Γ) - δ ≤
    logVolumeRatio g δ center (dyadicRadius l / 4)} β → dyadicRadius β ≤ dyadicRadius index / 1024

/-- In the rescaled original geometry, make one selection across the whole parent. The full
candidate balls cover its core, the quarter balls are pairwise disjoint, and both the number
of children and the available dyadic scales are bounded before choosing the manifold. -/
theorem exists_disjoint_deep_body_seeds {v δ D : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hD : 0 ≤ D) :
    ∃ (models : Finset (RoundSphereQuotient.{0,0} E 3)) (J N : ℕ),
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4^4 * v) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3*δ) →
      HasFourVolumeLowerBound g v → ∀ K ⊆ riemannianClosedBallOf g p D,
      ∃ (S : Finset K) (A : (j : K) → DeepBodySeed g hg δ j.val),
        S.card ≤ N ∧ (∀ j, (A j).index ≤ J ∧ (A j).model ∈ models) ∧
        (S : Set K).PairwiseDisjoint (fun j => riemannianClosedBallOf g (A j).center
          (dyadicRadius (A j).index / 4)) ∧
        ∀ y ∈ K, ∃ j ∈ S, y ∈ riemannianBallOf g (A j).center (dyadicRadius (A j).index) := by
  classical
  obtain ⟨models,J,_,_,hmodels,H⟩ := exists_deep_labeled_body_centers hv hδ hδ₁ le_rfl
  let a := dyadicRadius J
  have ha : 0 < a := dyadicRadius_pos J
  let R := D+1
  have hR : 0 < R := by dsimp [R]; linarith
  let ratio := hyperbolicRadialVolume 1 3 (R+a/8) / hyperbolicRadialVolume 1 3 (a/8/3)
  have hratio : 0 ≤ ratio := div_nonneg (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
    (hyperbolicRadialVolume_pos zero_le_one (by positivity)).le
  refine ⟨models,J,⌈ratio^2⌉₊,hmodels,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic hV K hK
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 4) M
  let := g.toPseudoMetricSpace
  have hex (z : K) : ∃ A : DeepBodySeed g hg δ z.val, A.index ≤ J ∧ A.model ∈ models := by
    have hvol := hV z.val 1 zero_lt_one le_rfl
    obtain ⟨i,hi,Q,hQ,x,hmove,hlabel,hdepth,_⟩ := H M g hg z.val hRic (by simpa using hvol)
      z.val (by
        change riemannianEDistOf g z.val z.val < ENNReal.ofReal 1
        rw [riemannianEDistOf_self]; norm_num)
    exact ⟨⟨x,i,Q,hmove,hlabel,hdepth⟩,hi,hQ⟩
  choose A hi hQ using hex
  let s (j : K) := dyadicRadius (A j).index
  have hs (j : K) : a ≤ s j ∧ s j ≤ 1 :=
    ⟨dyadicRadius_antitone (hi j),dyadicRadius_antitone (Nat.zero_le _)⟩
  have hmove (j : K) : dist j.val (A j).center ≤ s j/8 := by
    rw [dist_comm]
    have hh := (A j).displacement
    change (riemannianEDistOf g (A j).center j.val).toReal ≤ s j/8
    have hu := mul_le_mul_of_nonneg_right hδ₁ (dyadicRadius_pos (A j).index).le
    dsimp only [s]; nlinarith [dyadicRadius_pos (A j).index]
  have hl : RicciBoundedBelow g (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(1^2))) := by
    simpa using ricciBoundedBelow_of_metricRicci_norm_le g 3 (fun z => (hRic z).trans (by linarith))
  obtain ⟨T,_,hmesh,hcard⟩ := exists_finset_cover_riemannianClosedBall_of_ricci_lower g hg
    zero_le_one hR.le (show 0 < a/8 by positivity) hl p
  have hN : T.card ≤ ⌈ratio^2⌉₊ := by
    have hh : (T.card : ℝ≥0∞) ≤ ENNReal.ofReal ratio ^ 2 := by
      simpa only [ratio,finrank_euclideanSpace_fin] using hcard
    rw [← ENNReal.ofReal_pow hratio,← ENNReal.ofReal_natCast,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)] at hh
    exact_mod_cast hh.trans (Nat.le_ceil _)
  have ht (j : K) : ∃ t ∈ T, dist t (A j).center ≤ a/8 := by
    have hdj : dist p j.val ≤ D :=
      (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hD).mp (hK j.property)
    have hj : dist p (A j).center ≤ R := (dist_triangle _ j.val _).trans
      (by dsimp [R]; linarith [(hs j).2,hmove j])
    obtain ⟨t,ht,hd⟩ := hmesh (A j).center
      ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hR.le).mpr hj)
    refine ⟨t,ht,?_⟩
    rw [dist_comm]
    exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) (by positivity)).mp hd
  obtain ⟨S,hS,hd,hcov⟩ := exists_global_disjoint_body_seeds K (fun j => (A j).center) s ha hs
    hmove T ht
  refine ⟨S,A,hS.trans hN,fun j => ⟨hi j,hQ j⟩,?_,?_⟩
  · intro i hi j hj hij
    refine (hd hi hj hij).mono (fun y hy => ?_) (fun y hy => ?_) <;>
      rw [mem_closedBall,dist_comm] <;> exact
        (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _)
          (div_nonneg (dyadicRadius_pos _).le (by norm_num))).mp hy
  · intro y hy
    obtain ⟨j,hj,hnear⟩ := hcov y hy
    refine ⟨j,hj,?_⟩
    change riemannianEDistOf g (A j).center y < ENNReal.ofReal (s j)
    rw [← ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top _ _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (ha.le.trans (hs j).1)]
    rwa [dist_comm] at hnear

end DifferentialGeometry.FourManifold
