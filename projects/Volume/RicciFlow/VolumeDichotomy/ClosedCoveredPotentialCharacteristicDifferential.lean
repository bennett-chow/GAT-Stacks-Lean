/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeCharacteristicProduct

/-! # The physical time derivative and conservation of a transported potential -/
noncomputable section
open Set Filter Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.SpacetimeChart
universe u
variable {I : Set ℝ} {X : Type u} [TopologicalSpace X] {time : X → ℝ}
  {A : Set (SpacetimeChart I X time)} {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
/-- The ordinary time derivative measured at a fixed chart point is the
spacetime differential in the image of the physical unit time vector. -/
theorem temporal_mvfderiv_toCoveredSpacetime
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) 𝓘(ℝ) ∞ F)
    (p : φ.interiorTimeDomain × φ.Carrier) (u : ℝ → ℝ) {d : ℝ}
    (eq : ∀ r : φ.interiorTimeDomain, F (φ.toCoveredSpacetime hφ hn (r,p.2)) = u r)
    (hd : HasDerivAt u d p.1) :
    mvfderiv (coveredSpacetimeModel n) F (φ.toCoveredSpacetime hφ hn p)
      (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
        (φ.toCoveredSpacetime hφ hn) p (1,0)) = d := by
  let inc : φ.interiorTimeDomain → φ.interiorTimeDomain × φ.Carrier := fun r => (r,p.2)
  have hi : ContMDiff 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓡 φ.dim)) ∞ inc := contMDiff_id.prodMk contMDiff_const
  have hΦ := φ.contMDiff_toCoveredSpacetime hc hφ hn
  have deriv : mfderiv 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓡 φ.dim)) inc p.1 (1 : ℝ) = (1,0) := by
    rw [show inc = (fun r => (id r,(fun _ : φ.interiorTimeDomain => p.2) r)) from rfl,
      mfderiv_prodMk mdifferentiableAt_id mdifferentiableAt_const, mfderiv_id, mfderiv_const]
    rfl
  have funEq : F ∘ (φ.toCoveredSpacetime hφ hn ∘ inc) = u ∘ Subtype.val := funext eq
  have scalar := congrArg (fun G : φ.interiorTimeDomain → ℝ => mvfderiv 𝓘(ℝ) G p.1 (1 : ℝ)) funEq
  rw [mvfderiv_comp_apply p.1 (hF.mdifferentiableAt (by simp))
      ((hΦ.comp hi).mdifferentiableAt (by simp)),
    mfderiv_comp p.1 (hΦ.mdifferentiableAt (by simp)) (hi.mdifferentiableAt (by simp))] at scalar
  change mvfderiv (coveredSpacetimeModel n) F (φ.toCoveredSpacetime hφ hn p)
    (mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n) (φ.toCoveredSpacetime hφ hn) p
      (mfderiv 𝓘(ℝ) ((𝓘(ℝ)).prod (𝓡 φ.dim)) inc p.1 (1 : ℝ))) = _ at scalar
  have sub : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : φ.interiorTimeDomain → ℝ) p.1 :=
    contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)
  rw [deriv,
    mvfderiv_comp_apply p.1 hd.differentiableAt.mdifferentiableAt
      sub, mfderiv_subtype_val,
    mvfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at scalar
  change _ = (1 : ℝ) * d at scalar
  simpa only [one_mul] using scalar

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished potential has zero differential on the characteristic whenever
its fixed-point time derivative is its squared spatial gradient on the same chart. -/
theorem potential_differential_zero_on_physical_characteristic
    (hc : ∀ φ ∈ A, ∀ ψ ∈ A, φ.Compatible ψ)
    (φ : SpacetimeChart I X time) (hφ : φ ∈ A) (hn : φ.dim = n)
    {F : CoveredSpacetime A n → ℝ} (hF : ContMDiff (coveredSpacetimeModel n) 𝓘(ℝ) ∞ F)
    (p : φ.interiorTimeDomain × φ.Carrier) (u : ℝ → ℝ)
    (eq : ∀ r : φ.interiorTimeDomain, F (φ.toCoveredSpacetime hφ hn (r,p.2)) = u r) :
    let g := φ.metric (p.1 : ℝ)
    let f (y : φ.Carrier) := F (φ.toCoveredSpacetime hφ hn (p.1,y))
    let z := φ.toCoveredSpacetime hφ hn p
    let D := mfderiv ((𝓘(ℝ)).prod (𝓡 φ.dim)) (coveredSpacetimeModel n)
      (φ.toCoveredSpacetime hφ hn) p
    HasDerivAt u (normGradSqFun g f p.2) p.1 →
      mvfderiv (coveredSpacetimeModel n) F z (D (1, -gradientFun g f p.2)) = 0 := by
  intro g f z D timeLaw
  let v := gradientFun g f p.2
  have ht := temporal_mvfderiv_toCoveredSpacetime hc φ hφ hn hF p u eq timeLaw
  have hs := spatial_mvfderiv_toCoveredSpacetime hc φ hφ hn hF p v
  change mvfderiv (𝓡 φ.dim) f p.2 v = mvfderiv (coveredSpacetimeModel n) F z (D (0,v)) at hs
  have split : ((1,-v) : TangentSpace ((𝓘(ℝ)).prod (𝓡 φ.dim)) p) = (1,0) - (0,v) := by simp
  change mvfderiv (coveredSpacetimeModel n) F z (D (1,-v)) = 0
  rw [split, map_sub, map_sub, ← hs]
  change mvfderiv (coveredSpacetimeModel n) F z (D (1,0)) - mvfderiv (𝓡 φ.dim) f p.2 v = 0
  rw [ht, ← inner_gradientFun g f p.2 v]
  exact sub_self _

end RicciFlow.Geometry.SpacetimeChart
