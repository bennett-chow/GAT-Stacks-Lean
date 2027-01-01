/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLocal
import OriginalDiscEndTestsSources

/-! # Sharp local comparison on projective chart opens -/
noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

/-- An arbitrary scheme open on the given analytic charts has
arbitrarily small local distance loss in the chosen ambient open. -/
def nativeDiscIsoOpenLocalContract : Prop :=
  ∀ {l : ℕ} (w : Fin l → A) (hw : ∀ j, w j ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range w) = ⊤ →
    ∀ {M : Scheme.{0}} (j : M ⟶ Proj 𝒜) [IsClosedImmersion j]
      {Y : Type*} [TopologicalSpace Y] [T2Space Y] (m : Y → M)
      (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
      (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E) (k : Y → Fin l),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
      (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
      (∀ p, ∀ z ∈ U p, nativeDiscRegularPatch 𝒜 j w hw (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) z (k p)) →
      ∀ (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω] (W : TopologicalSpace.Opens Ω)
        (V : M.Opens), (∀ x : Ω, x ∈ W ↔ m x.val ∈ V) →
        ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (K : ℝ) (_ : 1 < K) (p : Ω),
          ∃ B ∈ 𝓝 p, ∀ x y : W, (x : Ω) ∈ B → (y : Ω) ∈ B →
            riemannianEDistOf (g.restrictOpen W) x y ≤
              ENNReal.ofReal K * (ENNReal.ofReal K * riemannianEDistOf g x y)

/-- Use the given projective coordinates on the ambient chart, then
pull one regular function into each preferred chart of the physical open. -/
theorem native_disc_iso_open_local : nativeDiscIsoOpenLocalContract 𝒜 := by
  intro l w hw hbw M j _ Y _ _ m ε _ E _ _ _ _ _ c U k hc hu hW Ω _ W V hV
  have htest (p : Y) (z : E) (hz : z ∈ U p) (hm : m ((c p).symm z) ∈ V) :
      ∃ f : E → ℂ, f z ≠ 0 ∧
        ∀ y ∈ U p, DifferentiableAt ℂ f y ∧ (f y ≠ 0 → m ((c p).symm y) ∈ V) := by
    let A := j ⁻¹ᵁ Proj.basicOpen 𝒜 (w (k p))
    have hA' : IsAffineOpen A :=
      (Proj.isAffineOpen_basicOpen 𝒜 _ (hw (k p)) Nat.one_pos).preimage j
    have hx : m ((c p).symm z) ∈ A := (hW p z hz).1.self_of_nhds
    obtain ⟨d, hsub, hd'⟩ := hA'.exists_basicOpen_le
      (⟨m ((c p).symm z), hm⟩ : V) hx
    obtain ⟨N, hn', g', hg', he'⟩ := native_disc_homogeneous_rows 𝒜 j
      (fun _ : Unit => w (k p)) (fun _ => hw (k p)) (fun _ (_ : Unit) => d)
    let γ' := (c p).symm
    let e' := fun y => ε (γ' y)
    let b' := Away.isLocalizationElem (hw (k p)) (hg' () ())
    let F := nativeDiscPatchEval 𝒜 j (m ∘ γ') e' (w (k p)) b'
    have hit (y) (hy : y ∈ U p) : F y ≠ 0 ↔ m (γ' y) ∈ M.basicOpen d := by
      have hy' : j (m (γ' y)) ∈ Proj.basicOpen 𝒜 (w (k p)) := (hW p y hy).1.self_of_nhds
      rw [← (he' () ()).2.2]
      simp only [F, nativeDiscPatchEval, Function.comp_apply, dite_eq_left hy']
      exact (native_disc_row_value 𝒜 j (m (γ' y)) (e' y) (hw (k p)) hy'
        (hg' () ()) hn').1
    refine ⟨F, (hit z hz).mpr hd', ?_⟩
    intro y hy
    exact ⟨(native_disc_pole_charts 𝒜 j w hw hbw (m ∘ γ') e' y (k p)
      (hW p y hy) b').differentiableAt (by simp),
      fun hne => hsub ((hit y hy).mp hne)⟩
  apply native_disc_open_local W
  intro p d
  let i : Ω → Y := Subtype.val
  let q := i p
  let R := i ∘ d.symm
  let B := c q ∘ R
  have hp : d.symm (d p) = p := d.left_inv (mem_chart_source E p)
  have hr : Tendsto R (𝓝 (d p)) (𝓝 q) := by
    have ht := (d.continuousAt_symm (d.map_source (mem_chart_source E p))).tendsto
    rw [hp] at ht
    exact (continuous_subtype_val.tendsto p).comp ht
  have hb := ((c q).continuousAt (hu q).1).tendsto.comp hr
  have hd : d ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Ω :=
    IsManifold.chart_mem_maximalAtlas p
  refine ⟨d.target ∩ (R ⁻¹' (c q).source ∩ B ⁻¹' U q), inter_mem
    (d.open_target.mem_nhds (d.map_source (mem_chart_source E p))) (inter_mem
      (hr ((c q).open_source.mem_nhds (hu q).1)) (hb ((hu q).2.1.mem_nhds (hu q).2.2.2))), ?_⟩
  rintro z ⟨_, hz, hz'⟩ hs
  have he (y) (hy : R y ∈ (c q).source) :
      (c q).symm (B y) = R y := (c q).left_inv hy
  obtain ⟨f, hf, hh⟩ := htest q (B z) hz' (by rw [he z hz]; exact (hV _).mp hs)
  refine ⟨f ∘ B, hf, ?_⟩
  rintro y ⟨hy, hy', hy''⟩
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i := contMDiff_subtype_val
  have hB : ContDiffAt ℂ ∞ B y := contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas (hc q) hy').comp y
      ((hi _).comp y (contMDiffAt_symm_of_mem_maximalAtlas hd hy)))
  refine ⟨(hh _ hy'').1.comp y (hB.differentiableAt (by simp)), fun h => (hV _).mpr ?_⟩
  have hh' := (hh (B y) hy'').2 h
  rw [he y hy'] at hh'
  exact hh'

open Lean.Elab.Command in
run_cmd elabCommand (← `(command| #print axioms native_disc_iso_open_local))

end DifferentialGeometry.PDE.RicciFlow
end
