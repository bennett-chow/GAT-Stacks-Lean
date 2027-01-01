import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularMarks.Encoding
import RicciFlow.CheegerNaber2015.FourManifold.NeckCorrection.Projection

/-! On a compact shell, finitely many angular and radial coordinates control orbit distance. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- A continuous observation which distinguishes the fibers of another observation
controls its modulus of continuity on any compact set. -/
theorem exists_uniform_fiber_tolerance {X A B : Type*} [TopologicalSpace X]
    [MetricSpace A] [PseudoMetricSpace B] {K : Set X} (hK : IsCompact K)
    {f : X → A} {g : X → B} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hsep : ∀ x ∈ K, ∀ y ∈ K, f x = f y → g x = g y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) < δ → dist (g x) (g y) < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (K × K) := {p | ε ≤ dist (g p.1.val) (g p.2.val)}
  have hg' := continuousOn_iff_continuous_domRestrict.mp hg
  have hf' := continuousOn_iff_continuous_domRestrict.mp hf
  have hc : IsCompact S := (isClosed_le continuous_const
    ((hg'.comp continuous_fst).dist (hg'.comp continuous_snd))).isCompact
  by_cases hn : S.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hn
      ((hf'.comp continuous_fst).dist (hf'.comp continuous_snd)).continuousOn
    refine ⟨dist (f p.1.val) (f p.2.val),dist_pos.mpr ?_,?_⟩
    · intro h
      have he := hsep _ p.1.property _ p.2.property h
      exact hε.not_ge (by simpa only [S,mem_ofPred_eq,he,dist_self] using hp)
    · intro x hx y hy hxy
      by_contra! hbad
      exact hxy.not_ge (hmin (show ((⟨x,hx⟩,⟨y,hy⟩) : K × K) ∈ S from hbad))
  · refine ⟨1,zero_lt_one,fun x hx y hy _ => ?_⟩
    exact lt_of_not_ge fun h => hn ⟨(⟨x,hx⟩,⟨y,hy⟩),h⟩

/-- The uncut observation in Cartesian covering coordinates. -/
def angularCartesianEncoding {n : ℕ} {Q : RoundSphereQuotient V 3} (W : Q.Q → Euc n)
    (x : V) : ℝ × Euc n := ((roundShellCover Q x).1.val,W (roundShellCover Q x).2)

theorem angularCartesianEncoding_smooth {n : ℕ} {Q : RoundSphereQuotient V 3} {W : Q.Q → Euc n}
    (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) :
    ContDiffOn ℝ ∞ (angularCartesianEncoding W) puncturedFourSpace := by
  have H := roundShellCover_smooth Q
  have hr : ContMDiff J 𝓘(ℝ) ∞ (fun p : positiveRadius × Q.Q => p.1.val) :=
    contMDiff_subtype_val.comp contMDiff_fst
  have h₁ := hr.comp_contMDiffOn H
  have h₂ := (hW.comp contMDiff_snd).comp_contMDiffOn H
  exact h₁.contDiffOn.prodMk h₂.contDiffOn

/-- Nearby finite observations on a fixed collar have nearby genuine lifts modulo the deck group. -/
theorem exists_deck_distance_tolerance {n : ℕ} (Q : RoundSphereQuotient V 3)
    {W : Q.Q → Euc n} (hW : ContMDiff (𝓡 3) (𝓡 n) ∞ W) (hinj : Injective W)
    {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ coordinateCollar 4 a b, ∀ y ∈ coordinateCollar 4 a b,
      dist (angularCartesianEncoding W x) (angularCartesianEncoding W y) < δ →
        ∃ γ : Q.ρ.range, dist x (γ.val y) < ε := by
  let := deckFintype Q
  have hpun : coordinateCollar 4 a b ⊆ puncturedFourSpace := fun z hz =>
    (norm_pos_iff.mp (ha.trans_le hz.1))
  have hL : LipschitzWith 1 (orbitProjection Q.ρ.range) := LipschitzWith.of_dist_le_mul
    fun x y => by simpa using dist_orbitProjection_le Q.ρ.range x y
  obtain ⟨δ,hδ,h⟩ := exists_uniform_fiber_tolerance (isCompact_coordinateCollar (n := 4) a b)
    ((angularCartesianEncoding_smooth hW).continuousOn.mono hpun) hL.continuous.continuousOn
    (fun x hx y hy he => (roundShellCover_eq_iff_orbitProjection_eq Q (hpun hx) (hpun hy)).mp
      (Prod.ext (Subtype.ext (congrArg Prod.fst he)) (hinj (congrArg Prod.snd he)))) hε
  refine ⟨δ,hδ,fun x hx y hy hxy => ?_⟩
  obtain ⟨γ,hγ⟩ := exists_dist_orbitProjection_eq Q.ρ.range x y
  exact ⟨γ,hγ ▸ h x hx y hy hxy⟩

end DifferentialGeometry.FourManifold
