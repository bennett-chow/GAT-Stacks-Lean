import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.CollaredCatalogue.Finite

/-! A bounded number of ends and finitely many quotient models give one finite marked catalogue. -/
noncomputable section
open Set Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
open DifferentialGeometry.Topology.Morse
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "I" => bodyMorseCoordinates 4

instance : Fintype BodyCutSide := ⟨{.keepInside,.keepOutside},fun x => by cases x <;> decide⟩

/-- A finite pattern records the number of ordered body ends, their quotient models and the
prescribed retained side at each attaching sphere. -/
abbrev FourBodyEndPattern (K : Type) (N : ℕ) := (n : Fin (N + 1)) × (Fin n.val → K × BodyCutSide)

set_option maxHeartbeats 2000000 in
-- The manifold and its boundary chart instances depend on both the end pattern and its body.
/-- One finite list for all patterns of at most N marked ends. The representative has the same
ordered model labels and the diffeomorphism agrees with all actual attaching coordinates. -/
theorem exists_finite_collared_catalogue_of_bounded_ends {K : Type} [Finite K]
    (Q : K → RoundSphereQuotient.{0, 0} V 3) (N : ℕ) (A : FourBodyEndPattern K N → Type*)
    (M : (b : FourBodyEndPattern K N) → A b → Type)
    [∀ b i, TopologicalSpace (M b i)] [∀ b i, ChartedSpace V (M b i)]
    [∀ b i, IsManifold (𝓡 4) ∞ (M b i)] [∀ b i, T2Space (M b i)]
    [∀ b i, T2Space (TangentBundle (𝓡 4) (M b i))] [∀ b i, SigmaCompactSpace (M b i)]
    [∀ b i, ConnectedSpace (M b i)] (g : ∀ b i, SmoothRiemannianMetric (𝓡 4) (M b i))
    (hg : ∀ b i, RiemannianMetricComplete (g b i)) (p : ∀ b i, M b i)
    (h : ∀ b (i : A b) (j : Fin b.1.val), FixedModelBodyEnd (g b i) (Q (b.2 j).1))
    {κ R r a₀ a₁ : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hr : 0 < r) (ha₀ : 0 < a₀)
    (hRic : ∀ b i, Riemannian.BonnetMyers.RicciBoundedBelow (g b i) (3 * (-(κ ^ 2))))
    (hlo : ∀ b i j, a₀ ≤ (h b i j).scale) (hup : ∀ b i j, (h b i j).scale ≤ a₁) :
    let ends b i j := (h b i j).central (b.2 j).2
    let f b i := jointBodyCut fun j => (ends b i j).face
    let body b i := {z | f b i z ≤ 3 / 32}
    (∀ b i, Pairwise fun j k => Disjoint (ends b i j).endRegion (ends b i k).endRegion) →
    (∀ b i, (body b i).Nonempty) →
    (∀ b i z, z ∈ body b i → ENNReal.ofReal r < harmonicRadius (g b i) z) →
    (∀ b i, body b i ⊆ riemannianClosedBallOf (g b i) (p b i) R) →
    ∃ (hf : ∀ (b : FourBodyEndPattern K N) (i : A b), ContMDiff I 𝓘(ℝ) ∞ (f b i))
      (hreg : ∀ (b : FourBodyEndPattern K N) (i : A b) (z : M b i),
        f b i z = 0 → ¬ IsCriticalPointAt I (f b i) z),
      (∀ b i, IsCompact {z | f b i z ≤ 0}) ∧
      ∃ S : Finset ((b : FourBodyEndPattern K N) × A b), ∀ b i, ∃ j : A b, ⟨b,j⟩ ∈ S ∧
        EquivalentCollaredFourBodyCuts (ends b i) (ends b j) (fun _ => Equiv.refl _)
          (hf b i) (hf b j) (hreg b i) (hreg b j) := by
  classical
  let := Fintype.ofFinite K
  intro ends f body hs hne hl hb
  have pack (b : FourBodyEndPattern K N) := exists_finite_angularly_marked_four_body_types
    (fun j => Q (b.2 j).1) (fun j => (b.2 j).2) (M b) (g b) (hg b) (p b) (h b)
    hκ hR hr ha₀ (hRic b) (hlo b) (hup b) (hs b) (hne b) (hl b) (hb b)
  let hf b := (pack b).choose
  let hreg b := (pack b).choose_spec.choose
  have hdata b := (pack b).choose_spec.choose_spec
  let S b := (hdata b).2.choose
  refine ⟨hf,hreg,fun b => (hdata b).1,Finset.univ.sigma S,fun b i => ?_⟩
  obtain ⟨j,hj,he⟩ := (hdata b).2.choose_spec i
  exact ⟨j,Finset.mem_sigma.mpr ⟨Finset.mem_univ _,hj⟩,he⟩

end DifferentialGeometry.FourManifold
