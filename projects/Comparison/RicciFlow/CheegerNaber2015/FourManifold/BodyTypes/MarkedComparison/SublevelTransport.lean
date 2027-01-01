import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.Collars.MarkedDiffeomorph
import DifferentialGeometry.Topology.Morse.SublevelInclusion

/-! Transfer of compact smooth body cuts between different ambient manifolds. -/
noncomputable section
open Set Filter Function Manifold TopologicalSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H H' M N : Type} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ (MorseModel (m + 1)) H} {I' : ModelWithCorners ℝ (MorseModel (m + 1)) H'}
  [I.Boundaryless] [I'.Boundaryless] [IsManifold I ∞ M] [IsManifold I' ∞ N]
local notation:max "Half" k:arg => morseModelWithCornersHalfSpace k

/-- A true diffeomorphism of original closed sublevel bodies from a relative comparison
on open neighborhoods. It fixes the prescribed marks in the comparison coordinates and
identifies the actual zero level on the boundary. -/
theorem exists_sublevel_diffeomorph_of_open_comparison
    (U : Opens M) (V : Opens N) (e : U ≃ₘ⟮I, I'⟯ V) {f : M → ℝ} {g : N → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hg : ContMDiff I' 𝓘(ℝ, ℝ) ∞ g)
    (hrf : ∀ x, f x = 0 → ¬ IsCriticalPointAt I f x)
    (hrg : ∀ x, g x = 0 → ¬ IsCriticalPointAt I' g x)
    (hU : ∀ x, f x ≤ 0 → x ∈ U) (hV : ∀ y, g y ≤ 0 → y ∈ V)
    (D : Set U) (hcomp : HasRelativeSublevelDiffeomorph I D (fun x : U => f x.val)
      (fun x : U => g (e x).val)) :
    letI := manifoldSublevelChartedSpace I f 0 hf hrf
    letI := manifoldSublevelChartedSpace I' g 0 hg hrg
    ∃ d : (SublevelSpace f 0) ≃ₘ⟮Half m, Half m⟯ (SublevelSpace g 0),
      (∀ z, (⟨z.val,hU z.val z.property⟩ : U) ∈ D →
        (d z).val = (e ⟨z.val,hU z.val z.property⟩).val) ∧
      ∀ z, g (d z).val = 0 ↔ f z.val = 0 := by
  let := manifoldSublevelChartedSpace I f 0 hf hrf
  let := manifoldSublevelChartedSpace I' g 0 hg hrg
  let a (z : SublevelSpace f 0) : U := ⟨z.val,hU z.val z.property⟩
  let b (z : SublevelSpace g 0) : V := ⟨z.val,hV z.val z.property⟩
  have ha : ContMDiff (Half m) I ∞ a := (ContMDiff.subtypeVal_comp_iff U a).mp
    (contMDiff_manifoldSublevelInclusion I f 0 hf hrf)
  have hb : ContMDiff (Half m) I' ∞ b := (ContMDiff.subtypeVal_comp_iff V b).mp
    (contMDiff_manifoldSublevelInclusion I' g 0 hg hrg)
  obtain ⟨Φ,Ψ,hΦ,hΨ,hfix,hs,hs',hz,hz'⟩ := hcomp
  let A (z : SublevelSpace f 0) : N := (e (Φ (a z))).val
  let B (z : SublevelSpace g 0) : M := (Ψ (e.symm (b z))).val
  have hAs : ContMDiff (Half m) I' ∞ A := contMDiff_subtype_val.comp
    (e.contMDiff.comp (hΦ.comp ha))
  have hBs : ContMDiff (Half m) I ∞ B := contMDiff_subtype_val.comp
    (hΨ.comp (e.symm.contMDiff.comp hb))
  have hneg (z : SublevelSpace g 0) : g (e (e.symm (b z))).val ≤ 0 := by
    rw [e.apply_symm_apply]
    exact z.property
  have hA (z : SublevelSpace f 0) : g (A z) ≤ 0 := (hs (a z) z.property).1
  have hB (z : SublevelSpace g 0) : f (B z) ≤ 0 := (hs' _ (hneg z)).1
  let d : (SublevelSpace f 0) ≃ₘ⟮Half m, Half m⟯ (SublevelSpace g 0) :=
    { toFun := fun z => ⟨A z,hA z⟩
      invFun := fun z => ⟨B z,hB z⟩
      left_inv := fun z => Subtype.ext (by
        change (Ψ (e.symm (e (Φ (a z))))).val = z.val
        rw [e.symm_apply_apply,(hs (a z) z.property).2])
      right_inv := fun z => Subtype.ext (by
        change (e (Φ (Ψ (e.symm (b z))))).val = z.val
        rw [(hs' _ (hneg z)).2,e.apply_symm_apply])
      contMDiff_toFun := contMDiff_sublevelCorestrict (I := I') g 0 hg hrg A hAs hA
      contMDiff_invFun := contMDiff_sublevelCorestrict (I := I) f 0 hf hrf B hBs hB }
  refine ⟨d,fun z hD => ?_,fun z => ⟨fun he => ?_,fun he => hz (a z) he⟩⟩
  · change (e (Φ (a z))).val = (e (a z)).val
    rw [(hfix (a z) hD).1]
  · have he' := hz' (Φ (a z)) he
    simpa only [(hs (a z) z.property).2] using he'

end DifferentialGeometry.FourManifold
