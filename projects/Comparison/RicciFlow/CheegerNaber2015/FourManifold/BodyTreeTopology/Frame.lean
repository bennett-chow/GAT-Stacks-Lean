import RicciFlow.CheegerNaber2015.FourManifold.BodyTreeTopology.OriginalChildren

/-! Geometry propagated from an original parent neck to its child body. -/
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
  {g : SmoothRiemannianMetric (𝓡 4) M} {hg : RiemannianMetricComplete g} {δ : ℝ}

/-- Data inherited from the actual incoming marked neck. The root has no incoming end and
uses the whole original manifold as its core. All distances are in this vertex's own metric. -/
structure BodyParentFrame (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g)
    (δ : ℝ) (models : Finset (RoundSphereQuotient.{0, 0} V 3)) (D c : ℝ) (L : ℕ) where
  center : M
  core : Set M
  core_cap : core ⊆ riemannianClosedBallOf g center D
  incoming : ℕ
  at_most_one : incoming ≤ 1
  model : Fin incoming → models
  collar : (j : Fin incoming) → FixedModelBodyEnd g (model j).val
  scale : ∀ j, (collar j).scale = 1 / 20
  clear : ∀ y ∈ core, ∀ x, (riemannianEDistOf g x y).toReal ≤ 1 →
    ∀ j, x ∉ ((collar j).central .keepInside).endRegion
  cap : ∀ x, (∀ j, ((collar j).central .keepInside).face x ≤ 3 / 32) →
    x ∈ riemannianClosedBallOf g center D
  regular : ∀ x, (∀ j, ((collar j).central .keepInside).face x ≤ 3 / 32) → x ∉ core →
    ENNReal.ofReal c < ellipticHarmonicRadius g (1 / 2) 2 x
  order : ℕ
  smaller : ∀ y ∈ core, ∀ B : DeepBodySeed g hg δ y,
    Nat.card B.model.Γ ≤ L → Nat.card B.model.Γ < order

variable {models : Finset (RoundSphereQuotient.{0, 0} V 3)} {D c : ℝ} {L : ℕ}

/-- The original ambient diameter gives the root without an artificial boundary collar. -/
def BodyParentFrame.root (p : M) (hcap : ∀ x, x ∈ riemannianClosedBallOf g p D) :
    BodyParentFrame g hg δ models D c L where
  center := p
  core := univ
  core_cap := fun x _ => hcap x
  incoming := 0
  at_most_one := by decide
  model := fun j => Fin.elim0 j
  collar := fun j => Fin.elim0 j
  scale := fun j => Fin.elim0 j
  clear := fun _ _ _ _ j => Fin.elim0 j
  cap := fun x _ => hcap x
  regular := fun _ _ h => (h trivial).elim
  order := L+1
  smaller := fun _ _ _ hh => Nat.lt_succ_of_le hh

/-- The incoming central collar of a genuine terminal neck, in the next selection unit.
It has fixed physical length twenty, independent of the length of the neck just traversed. -/
def MarkedBodyChild.nextFrame {K : Set M} (C : MarkedBodyChild g hg δ K) (hQ : C.model ∈ models)
    (hD : 38 ≤ D) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hRic : ∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ 3 * δ)
    (hcollar : ∀ x, 16 ≤ (riemannianEDistOf C.centerData.rescaled x C.centerData.center).toReal →
      (riemannianEDistOf C.centerData.rescaled x C.centerData.center).toReal ≤ 48 →
      ENNReal.ofReal c < ellipticHarmonicRadius C.centerData.rescaled (1 / 2) 2 x) :
    BodyParentFrame C.centerData.rescaled C.centerData.complete δ models D c L := by
  let A := C.centerData
  let G := A.rescaled
  let e : FixedModelBodyEnd G C.model := C.edge.first.normalize A.unit_pos
  have he : e.center = A.center := C.edge.first_center
  have hscale : e.scale = 1/20 := by
    change C.edge.first.scale*A.unit = _
    rw [C.edge.first_scale]
    dsimp only [A,TerminalBodySeed.unit]
    field_simp [(dyadicRadius_pos C.centerData.last).ne']
    ring
  let := Manifold.metrizableSpace (𝓡 4) M
  let := G.toPseudoMetricSpace
  have hball (x : M) {r : ℝ} (hr : 0 ≤ r) :
      x ∈ riemannianClosedBallOf G A.center r ↔ dist x A.center ≤ r := by
    change riemannianEDistOf G A.center x ≤ _ ↔ _
    rw [riemannianEDistOf_comm, ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top _ _ _) hr]
    rfl
  let K' := riemannianClosedBallOf G A.center 16
  have hcap (x : M) (hx : (e.central .keepInside).face x ≤ 3/32) : dist x A.center < 38 := by
    have hs := e.upper_distance_of_buffered_inner_face x hx
    rw [he,hscale] at hs
    change 1/20*dist x A.center < 15/8 at hs
    linarith
  refine ⟨A.center,K',fun x hx => (hball x (by linarith)).mpr
    (((hball x (by norm_num)).mp hx).trans (by linarith)),1,le_rfl,fun _ => ⟨C.model,hQ⟩,
    fun _ => e,fun _ => hscale,?_,?_,?_,Nat.card A.model.Γ,?_⟩
  · intro y hy x hxy j
    rw [e.keepInside_endRegion]
    change ¬ 9/8 ≤ e.scale*(riemannianEDistOf G x e.center).toReal
    rw [he,hscale]
    change ¬ 9/8 ≤ 1/20*dist x A.center
    change dist x y ≤ 1 at hxy
    linarith only [hxy,(hball y (by norm_num)).mp hy,dist_triangle x y A.center]
  · intro x hx
    exact (hball x (by linarith)).mpr ((hcap x (hx 0)).le.trans hD)
  · intro x hx hn
    apply hcollar x
    · exact (not_le.mp fun h => hn ((hball x (by norm_num)).mpr h)).le
    · exact (hcap x (hx 0)).le.trans (by norm_num)
  · intro y hy B _
    exact (A.child_order hδ hδ₁ hRic hy B).2

end DifferentialGeometry.FourManifold
