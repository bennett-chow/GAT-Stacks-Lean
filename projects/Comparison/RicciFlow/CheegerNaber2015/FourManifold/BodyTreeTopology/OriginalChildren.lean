import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.MarkedEdge
import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.BufferedFaces
import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.ParentUnits

/-! Uniformly many disjoint original marked cylinders leaving a regular bounded core. -/

noncomputable section
open Set Metric Manifold MeasureTheory
open scoped ContDiff Manifold NNReal ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Geometry.Curvature Tensor0SBundle Integral.Measure
  VolumeScales HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {δ : ℝ} {K : Set M}

/-- Both original attachment faces of one selected child, with its common angular quotient. -/
structure MarkedBodyChild (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ : ℝ) (K : Set M) where
  seed : K
  centerData : TerminalBodySeed g hg δ seed.val
  model : RoundSphereQuotient.{0, 0} V 3
  edge : BodyNeckEdge g centerData.center model (5 * dyadicRadius centerData.last / 4)
    (dyadicRadius centerData.index / 8)

omit [T2Space (TangentBundle (𝓡 4) M)] in
/-- The excised central face varies only inside the selected quarter ball. -/
theorem MarkedBodyChild.outgoing_subset_quarter (C : MarkedBodyChild g hg δ K) :
    (C.edge.second.central .keepOutside).endRegion ⊆
      riemannianClosedBallOf g C.centerData.center (dyadicRadius C.centerData.index / 4) := by
  rw [FixedModelBodyEnd.keepOutside_endRegion,C.edge.second_scale,C.edge.second_center]
  intro y hy
  let s := dyadicRadius C.centerData.index
  have hs : 0 < s := dyadicRadius_pos _
  change (s/8)⁻¹*(riemannianEDistOf g y C.centerData.center).toReal ≤ 15/8 at hy
  rw [← div_eq_inv_mul,div_le_iff₀ (by positivity : 0 < s/8)] at hy
  change riemannianEDistOf g C.centerData.center y ≤ ENNReal.ofReal (s/4)
  rw [riemannianEDistOf_comm]
  exact (ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) (by positivity)).mpr
    (by linarith)

omit [T2Space (TangentBundle (𝓡 4) M)] in
/-- The whole retained buffered side of an outgoing collar stays in the original regular region. -/
theorem MarkedBodyChild.far_of_buffered_face (C : MarkedBodyChild g hg δ K) (x : M)
    (hx : (C.edge.second.central .keepOutside).face x ≤ 3 / 32) :
    dyadicRadius C.centerData.index / 16 ≤ (riemannianEDistOf g x C.centerData.center).toReal := by
  have hh := C.edge.second.lower_distance_of_buffered_outer_face x hx
  rw [C.edge.second_scale,C.edge.second_center,← div_eq_inv_mul,lt_div_iff₀
    (div_pos (dyadicRadius_pos _) (by norm_num : (0:ℝ) < 8))] at hh
  linarith [dyadicRadius_pos C.centerData.index]

/-- Disjoint marked cylinders and order-tested children for the entire original parent core.
The number of edges and the floor of their outer radii are uniform across all original
manifolds and bounded parents. Whole balls with trivial group are kept in the regular body. -/
theorem exists_bounded_marked_body_children {v ε : ℝ} (hv : 0 < v)
    (hε : 0 < ε) (hε' : 5 * ε ≤ 1 / 64) :
    ∃ models : Finset (RoundSphereQuotient.{0, 0} V 3), ∃ η > (0 : ℝ),
    ∀ δ : ℝ, 0 < δ → δ ≤ η → ∀ D : ℝ, 0 ≤ D →
    ∃ (J N L : ℕ) (c : ℝ), 0 < c ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ) →
      HasFourVolumeLowerBound g v → ∀ K ⊆ riemannianClosedBallOf g p D,
      ∃ n ≤ N, ∃ C : Fin n → MarkedBodyChild g hg δ K,
        (∀ i, (C i).model ∈ models ∧ (C i).centerData.index ≤ J ∧
          Nat.card (C i).centerData.model.Γ ≤ L) ∧
        (Pairwise fun i j => Disjoint
          (riemannianClosedBallOf g (C i).centerData.center
            (dyadicRadius (C i).centerData.index / 4))
          (riemannianClosedBallOf g (C j).centerData.center
            (dyadicRadius (C j).centerData.index / 4))) ∧
        ∀ x ∈ K, (∀ i, ((C i).edge.second.central .keepOutside).face x ≤ 3 / 32) →
          ENNReal.ofReal c < ellipticHarmonicRadius g (1 / 2) 2 x := by
  classical
  obtain ⟨catalog,τ,hτ,_,HP⟩ := exists_terminal_body_seed_charts hv hε
  obtain ⟨σ,hσ,H⟩ := exists_disjoint_terminal_body_seeds hv
  refine ⟨catalog,min σ τ,lt_min hσ hτ,?_⟩
  intro δ hδ hδη D hD
  obtain ⟨model,J,N,c,hc,_,HC⟩ := H δ hδ (hδη.trans (min_le_left ..)) D hD
  let L := model.sup (fun Q => Nat.card Q.Γ)
  refine ⟨J,N,L,c,hc,?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic hV K hK
  obtain ⟨S,A,hcard,hmodel,hdis,hreg⟩ := HC M g hg p hRic hV K hK
  have hEdge (j : S) : ∃ Q ∈ catalog, Nonempty (BodyNeckEdge g (A j).center Q
      (5*dyadicRadius (A j).last/4) (dyadicRadius (A j).index/8)) := by
    obtain ⟨Q,hQ,P,hP⟩ := HP M g hg δ _ (A j) hδ (hδη.trans (min_le_right ..)) hRic hV
    exact ⟨Q,hQ,exists_bodyNeckEdge_of_terminal_chart (A j) hε hε' hP⟩
  choose Q hQ edge using hEdge
  let C (j : S) : MarkedBodyChild g hg δ K := ⟨j.val,A j,Q j,(edge j).some⟩
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (n := S.card) (by simp)).symm
  have Horder (j : S) : Nat.card (A j).model.Γ ≤ L :=
    Finset.le_sup (f := fun Q : RoundSphereQuotient.{0, 0} V 3 => Nat.card Q.Γ) (hmodel j).2
  refine ⟨S.card,hcard,C ∘ e,fun i => ⟨hQ _,(hmodel _).1,Horder (e i)⟩,
    fun i j hij => hdis (fun he => hij (e.injective he)),?_⟩
  intro x hx hfar
  apply hreg x hx
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact (C (e i)).far_of_buffered_face x (hfar i)

end DifferentialGeometry.FourManifold
