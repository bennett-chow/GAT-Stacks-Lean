/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import InitialSegmentSobolev
import LiftedRestartInputs
import OpenBackground

/-! # Uniform Sobolev bounds for the actual lifted restart -/

noncomputable section

open Set Filter MeasureTheory Manifold Bundle
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open FCapacityCanonicalApproximation
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Nontrivial E]
    [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]

attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


local notation "IC" => 𝓘(ℂ, E)

open DifferentialGeometry.DifferentialForm

open private pluri_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpluri

omit [Nontrivial E] in
/-- Compare the supplied metric with the regular one on both real slots.
Allow the compact model to live in a different universe from the regular one. -/
theorem regular_pullback_slice {G : Type*} [TopologicalSpace G] [ChartedSpace E G]
    [IsManifold IC ∞ G] {V : Type} [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold IC ∞ V] (j : G → V) (hj : ContMDiff IC IC ∞ j)
    {g : SmoothRiemannianMetric II G} {h : SmoothRiemannianMetric II V}
    (iso : nativeDiscPointIsometry g h j) (hk : CanonicalKahlerPotential.IsKahler h)
    {A χ : Form E V 2} {φ : C^∞⟮II, V; ℝ⟯} {t : ℝ}
    (he : canonicalFundamentalForm h = A + t • χ + manifoldDdc J φ φ.contMDiff) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj
    let f : C^∞⟮II, G; ℝ⟯ := ⟨φ ∘ j, φ.contMDiff.comp cj⟩
    CanonicalKahlerPotential.IsKahler g ∧ canonicalFundamentalForm g =
      pullback j cj A + t • pullback j cj χ + manifoldDdc J f f.contMDiff := by
  intro cj f
  have hjJ := fun x => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)
  have herm : CanonicalKahler.Hermitian g := by
    intro x v w
    rw [iso, iso x v w, hjJ, hjJ, hk.1]
  have form : canonicalFundamentalForm g = pullback j cj (canonicalFundamentalForm h) := by
    apply ContMDiffSection.ext
    intro x
    ext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, pluri_pair, canonicalFundamentalForm_apply g herm,
      canonicalFundamentalForm_apply h hk.1, iso, hjJ]
  refine ⟨⟨herm, ?_⟩, ?_⟩
  · rw [form, ← exteriorDerivative_pullback, hk.2]
    ext x v
    simp [pullback_apply]
  rw [form, he, pullback_add, pullback_add, pullback_smul,
    pullback_manifoldDdc J J _ (fun x w => hjJ x w)]
  rfl

set_option maxHeartbeats 1600000 in
-- Compare the two regular forms with the restricted compact forms and
-- transport the metric without choosing another representative.
/-- The normalized outgoing potentials keep their original right trace.
Use a single pole for the whole interval, before shortening the segment. -/
theorem lifted_restart_sobolev (H : SmoothRiemannianMetric II M) : LiftedRestartSobolev H := by
  intro hH Ω _ hne hfull V _ _ _ _ _
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro j hj X Y Z α ι κ _ _ _ _ n p f hf w P Q pM qM lab₀ lab cp cq cl₀ cl hX compat₀ compat
    A₀ B₀ χ ha hb A B hA hB sa sb pos T L hT hL hclass ℓ hkℓ hn hpole μ φ metric sol hK
    U hU trace g hg dom
  obtain ⟨eA, _, b, hend⟩ := cover_gauge p f hf lab qM cq hX Ω j hj compat A B A₀ B₀ χ T
    hclass cl pM lab₀ cp cl₀ compat₀ hA ha hB hb
  have poles := positive_poles_of_resolution Ω hT (open_semipos Ω sa) b hend ℓ hkℓ hn hpole
  let cj := SchwarzPotential.contMDiff_real_of_complex hj
  let F := fun t => (⟨φ t ∘ j, (φ t).contMDiff.comp cj⟩ : C^∞⟮II, Ω; ℝ⟯)
  obtain ⟨W, s, hs, lp, cw, pw, major⟩ := dom
  obtain ⟨ε, hε, hu⟩ := trace
  have hpos : ∃ G : Set M, IsOpen G ∧ G.Nonempty ∧ ∀ y ∈ G, PosAt A y :=
    ⟨Ω, Ω.isOpen, ⟨hne.some, hne.some.property⟩, fun y hy => pos ⟨y, hy⟩⟩
  have kg (t : ℝ) (ht : t ∈ Ioo 0 L) :=
    regular_pullback_slice j hj (hg t) (hK t ht) (sol.2.2.1 t ht).2
  refine initial_segment_sobolev H hH Ω hne hfull W s hs lp cw pw A B hA.1 hB.1 sa sb hpos
    g (pullback j cj χ) F (U ∘ pM) b T hT (hU.comp cp) ε hε hu
    (fun t ht => (kg t ⟨ht.1, ht.2.trans hL⟩).1) ?_ ?_ poles major
  · dsimp only at hend
    rw [smul_smul, show 2 * T * (-(1 / 2 : ℝ)) = -T by ring, neg_smul, sub_neg_eq_add] at hend
    exact hend
  · intro t ht
    dsimp only
    rw [eA]
    exact (kg t ⟨ht.1, ht.2.trans hL⟩).2

end MMPCheck.Projective
end
