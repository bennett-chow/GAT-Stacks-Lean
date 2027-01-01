import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.GlobalSelection
import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.AnnularRadius
import RicciFlow.CheegerNaber2015.FourManifold.BubbleTree.Alternatives

/-! Original terminal necks surrounding the irregular points of a bounded parent core. -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)

/-- One nontrivial selected child, at the last scale before its volume drop. -/
structure TerminalBodySeed {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ : ℝ) (a : M) extends DeepBodySeed g hg δ a where
  nontrivial : 1 < Nat.card model.Γ
  last : ℕ
  greatest : IsGreatest {l : ℕ | Real.log (Nat.card model.Γ) - δ ≤
    logVolumeRatio g δ center (dyadicRadius l / 4)} last

/-- At all sufficiently small original Ricci tolerances the only removed children have a
nontrivial group, a terminal scale, and disjoint quarter balls. Outside still smaller balls
the entire parent has a uniform harmonic-radius bound. -/
theorem exists_disjoint_terminal_body_seeds {v : ℝ} (hv : 0 < v) :
    ∃ η > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ η → ∀ D : ℝ, 0 ≤ D →
    ∃ (models : Finset (RoundSphereQuotient.{0, 0} E 3)) (J N : ℕ) (c : ℝ), 0 < c ∧
    (∀ Q ∈ models, (Nat.card Q.Γ : ℝ) * (Real.exp (-6) / 4 ^ 4 * v) ≤
      euclideanUnitBallVolume 4) ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      HasFourVolumeLowerBound g v → ∀ K ⊆ riemannianClosedBallOf g p D,
      ∃ (S : Finset K) (A : (j : S) → TerminalBodySeed g hg δ j.val.val),
        S.card ≤ N ∧ (∀ j, (A j).index ≤ J ∧ (A j).model ∈ models) ∧
        (Pairwise fun i j : S => Disjoint
          (riemannianClosedBallOf g (A i).center (dyadicRadius (A i).index / 4))
          (riemannianClosedBallOf g (A j).center (dyadicRadius (A j).index / 4))) ∧
        ∀ y ∈ K, (∀ j, dyadicRadius (A j).index / 16 ≤
          (riemannianEDistOf g y (A j).center).toReal) →
          ENNReal.ofReal c < ellipticHarmonicRadius g (1 / 2) 2 y := by
  classical
  obtain ⟨r,hr,σ,hσ,H⟩ := exists_elliptic_charts_on_body_seed_annuli hv
    (show (0:ℝ) < 1/16 by norm_num) (show (2:ℝ) < 4 by norm_num)
  obtain ⟨τ,r₀,hτ,hr₀,L⟩ := exists_labeled_body_alternative
  refine ⟨min 1 (min σ τ),lt_min zero_lt_one (lt_min hσ hτ),?_⟩
  intro δ hδ hδη D hD
  have hδ₁ := hδη.trans (min_le_left ..)
  have hδσ := (hδη.trans (min_le_right ..)).trans (min_le_left ..)
  have hδτ := (hδη.trans (min_le_right ..)).trans (min_le_right ..)
  obtain ⟨models,J,N,hmodels,HG⟩ := exists_disjoint_deep_body_seeds hv hδ hδ₁ hD
  let c := min r r₀ * dyadicRadius J / 2
  have hc : 0 < c := half_pos (mul_pos (lt_min hr hr₀) (dyadicRadius_pos J))
  refine ⟨models,J,N,c,hc,hmodels,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic hV K hK
  obtain ⟨T,A,hcard,hA,hdis,hcov⟩ := HG M g hg p hRic hV K hK
  let S := T.filter (fun i => 1 < Nat.card (A i).model.Γ)
  have hnon (j : S) : 1 < Nat.card (A j.val).model.Γ := (Finset.mem_filter.mp j.property).2
  have hβ (j : S) : ∃ β, IsGreatest {l : ℕ | Real.log (Nat.card (A j.val).model.Γ) - δ ≤
      logVolumeRatio g δ (A j.val).center (dyadicRadius l/4)} β := by
    rcases L M g hg _ _ _ δ hδ hδτ hRic (A j.val).label with ha | ha
    · exact False.elim ((hnon j).ne' ha.1)
    · exact ha.2
  choose last hlast using hβ
  let B (j : S) : TerminalBodySeed g hg δ j.val.val := ⟨A j.val,hnon j,last j,hlast j⟩
  refine ⟨S,B,(Finset.card_filter_le ..).trans hcard,fun j => hA j.val,?_,?_⟩
  · exact fun i j hij => hdis (Finset.mem_filter.mp i.property).1
      (Finset.mem_filter.mp j.property).1 (fun he => hij (Subtype.ext he))
  intro y hy hfar
  obtain ⟨i,hi,hyi⟩ := hcov y hy
  let s := dyadicRadius (A i).index
  have hs : 0 < s := dyadicRadius_pos _
  have hs₀ : dyadicRadius J ≤ s := dyadicRadius_antitone (hA i).1
  have hcmp (k : ℝ) (hk : min r r₀ ≤ k) : c < k*s := by
    have h := mul_le_mul hk hs₀ (dyadicRadius_pos J).le ((lt_min hr hr₀).le.trans hk)
    dsimp only [c] at hc ⊢; linarith
  have htarget (k : ℝ) (hk : min r r₀ ≤ k) (hh : HasEllipticChart g (1/2) 2 y (k*s)) :
      ENNReal.ofReal c < ellipticHarmonicRadius g (1/2) 2 y :=
    (ENNReal.ofReal_lt_ofReal_iff').mpr ⟨hcmp k hk,hc.trans (hcmp k hk)⟩ |>.trans_le
      hh.le_radius
  rcases L M g hg _ _ _ δ hδ hδτ hRic (A i).label with ⟨_,hrg⟩ | ⟨hord,_⟩
  · exact htarget r₀ (min_le_right ..) (hrg y (show riemannianEDistOf g (A i).center y <
      ENNReal.ofReal s from hyi).le)
  · let j : S := ⟨i,Finset.mem_filter.mpr ⟨hi,hord⟩⟩
    have hd := hfar j
    have hnear : (riemannianEDistOf g y (A i).center).toReal < s := by
      rw [riemannianEDistOf_comm,← ENNReal.toReal_ofReal hs.le]
      exact (ENNReal.toReal_lt_toReal (riemannianEDistOf_ne_top g (A i).center y)
        ENNReal.ofReal_ne_top).mpr hyi
    exact htarget r (min_le_left ..) (H M g hg (A i).center δ s hδ.le hδσ hs
      (dyadicRadius_antitone (Nat.zero_le _)) hRic hV ((A i).label.good.le.trans hδσ) y
      (by change s/16 ≤ _ at hd; linarith) (by linarith))

end DifferentialGeometry.FourManifold
