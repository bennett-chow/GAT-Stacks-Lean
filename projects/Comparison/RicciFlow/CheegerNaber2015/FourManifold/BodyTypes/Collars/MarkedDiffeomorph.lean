import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Collars.Sublevel

/-! The actual smooth diffeomorphism of compact sublevels, including marked values. -/
noncomputable section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H M : Type} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} [I.Boundaryless] [IsManifold I ∞ M]

/-- The ambient comparison induces a diffeomorphism for the canonical smooth structures
with boundary. The resulting map fixes the protected subset and identifies the level sets. -/
theorem HasRelativeSublevelDiffeomorph.exists_diffeomorph {f g : M → ℝ} {D : Set M}
    (h : HasRelativeSublevelDiffeomorph I D f g)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hrf : ∀ x, f x = 0 → ¬ IsCriticalPointAt I f x)
    (hrg : ∀ x, g x = 0 → ¬ IsCriticalPointAt I g x) :
    let := manifoldSublevelChartedSpace I f 0 hf hrf
    let := manifoldSublevelChartedSpace I g 0 hg hrg
    ∃ e : (SublevelSpace f 0) ≃ₘ⟮morseModelWithCornersHalfSpace m,
        morseModelWithCornersHalfSpace m⟯ (SublevelSpace g 0),
      (∀ x, x.val ∈ D → (e x).val = x.val) ∧ (∀ x, g (e x).val = 0 ↔ f x.val = 0) := by
  let := manifoldSublevelChartedSpace I f 0 hf hrf
  let := manifoldSublevelChartedSpace I g 0 hg hrg
  obtain ⟨Φ,Ψ,hΦ,hΨ,hD,hs,hs',hb,hb'⟩ := h
  have hlt (x : M) (hx : f x < 0) : g (Φ x) < 0 := by
    refine lt_of_le_of_ne (hs x hx.le).1 (fun hz => hx.ne ?_)
    simpa [(hs x hx.le).2] using hb' (Φ x) hz
  have hlt' (x : M) (hx : g x < 0) : f (Ψ x) < 0 := by
    refine lt_of_le_of_ne (hs' x hx.le).1 (fun hz => hx.ne ?_)
    simpa [(hs' x hx.le).2] using hb (Ψ x) hz
  let e : SublevelSpace f 0 ≃ SublevelSpace g 0 :=
    { toFun := fun x => ⟨Φ x.val,(hs _ x.property).1⟩
      invFun := fun y => ⟨Ψ y.val,(hs' _ y.property).1⟩
      left_inv := fun x => Subtype.ext (hs _ x.property).2
      right_inv := fun y => Subtype.ext (hs' _ y.property).2 }
  let d : (SublevelSpace f 0) ≃ₘ⟮morseModelWithCornersHalfSpace m,
      morseModelWithCornersHalfSpace m⟯ (SublevelSpace g 0) :=
    { toEquiv := e
      contMDiff_toFun := contMDiff_manifoldSublevelMap (I := I) f g 0 0 hf hg hrf hrg
        Φ hΦ (fun x hx => (hs x hx).1) hb hlt
      contMDiff_invFun := contMDiff_manifoldSublevelMap (I := I) g f 0 0 hg hf hrg hrf
        Ψ hΨ (fun x hx => (hs' x hx).1) hb' hlt' }
  exact ⟨d,fun x hx => (hD x hx).1,fun x => ⟨fun hz => by
    simpa [(hs x.val x.property).2] using hb' (Φ x.val) hz, hb x.val⟩⟩

end DifferentialGeometry.FourManifold
