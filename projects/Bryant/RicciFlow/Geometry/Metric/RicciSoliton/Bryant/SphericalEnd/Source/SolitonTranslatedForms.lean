/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonAxialTimeCollapse
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPair
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Smooth metric convergence along the entire translated axis in a moving leaf chart -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Calculus.Compactness
variable {E F T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
set_option maxHeartbeats 600000 in
-- Elaborate the successive compact-convergence compositions through the moving frame.
/-- Freeze the shrinking parabolic time on an arbitrary compact subset of the
extended spatial axis. Both the leaf marking and its ambient frame may vary. -/
theorem translated_form_convergence {U : Set E} {V : Set (ℝ × F)}
    (hU : IsOpen U) (hV : IsOpen V) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {t₀ : E → ℝ} (ht₀ : ContDiffOn ℝ ∞ t₀ U)
    {y : ℕ → E → F} {y₀ : E → F} (hy : MapCInfConvergenceOnCompacts U y y₀)
    (hyc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (y n) U) (hy₀ : ContDiffOn ℝ ∞ y₀ U)
    (hm : ∀ x ∈ U, (t₀ x, y₀ x) ∈ V)
    {L : ℕ → E → (T →L[ℝ] F)} {L₀ : E → (T →L[ℝ] F)}
    (hL : MapCInfConvergenceOnCompacts U L L₀)
    (hLc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (L n) U) (hL₀ : ContDiffOn ℝ ∞ L₀ U)
    {A : ℕ → ℝ × F → F →L[ℝ] F →L[ℝ] ℝ} {A₀ : ℝ × F → F →L[ℝ] F →L[ℝ] ℝ}
    (hA : MapCInfConvergenceOnCompacts V A A₀)
    (hAc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (A n) V) (hA₀ : ContDiffOn ℝ ∞ A₀ V) :
    MapCInfConvergenceOnCompacts (univ ×ˢ U)
      (fun n (q : ℝ × E) => pullbackForm (A n (t₀ q.2 + d n * q.1, y n q.2), L n q.2))
      (fun (q : ℝ × E) => pullbackForm (A₀ (t₀ q.2, y₀ q.2), L₀ q.2)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  let : ProperSpace (T →L[ℝ] F) := FiniteDimensional.proper ℝ _
  let W := (univ : Set ℝ) ×ˢ U
  have hW : IsOpen W := isOpen_univ.prod hU
  let X := V ×ˢ (univ : Set (T →L[ℝ] F))
  have hX : IsOpen X := hV.prod isOpen_univ
  have hmW : MapsTo (Prod.snd : ℝ × E → E) W U := fun _ hq => hq.2
  have htW := ht₀.comp contDiffOn_snd hmW
  let τ := fun n (q : ℝ × E) => t₀ q.2 + d n * q.1
  have hτ : MapCInfConvergenceOnCompacts W τ (fun q => t₀ q.2) := by
    have ht := mapCInfConvergenceOnCompacts_of_tendsto_parameter (A := univ)
      (G := fun (r : ℝ) (q : ℝ × E) => t₀ q.2 + r * q.1) hW
      ((htW.comp contDiffOn_snd (fun _ hq => hq.2)).add (contDiffOn_fst.mul contDiffOn_snd.fst)) d
      (fun _ => mem_univ _) (mem_univ 0) hd
    simpa only [zero_mul, add_zero] using ht
  have hy' := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hW hU y y₀
    Prod.snd hy hyc hy₀ contDiffOn_snd hmW
  have hL' := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hW hU L L₀
    Prod.snd hL hLc hL₀ contDiffOn_snd hmW
  have hτc (n : ℕ) : ContDiffOn ℝ ∞ (τ n) W :=
    htW.add (contDiffOn_const.mul contDiffOn_fst)
  have hyc' := hyc.mono fun _ h => h.comp contDiffOn_snd hmW
  have hy₀' := hy₀.comp contDiffOn_snd hmW
  have hLc' := hLc.mono fun _ h => h.comp contDiffOn_snd hmW
  have hL₀' := hL₀.comp contDiffOn_snd hmW
  have hin := mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth hW _ _ _ _
    hτ hy' (Eventually.of_forall hτc) htW hyc' hy₀'
  have hinc := hyc'.mono fun n h => (hτc n).prodMk h
  have hin₀ : ContDiffOn ℝ ∞ (fun q : ℝ × E => (t₀ q.2, y₀ q.2)) W := htW.prodMk hy₀'
  have hargs := mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth hW _ _ _ _
    hin hL' hinc hin₀ hLc' hL₀'
  have hmX : MapsTo (Prod.fst : (ℝ × F) × (T →L[ℝ] F) → _) X V := fun _ hx => hx.1
  have hA' := mapCInfConvergenceOnCompacts_precomp_of_eventually_smooth hX hV A A₀
    Prod.fst hA hAc hA₀ contDiffOn_fst hmX
  have hAc' := hAc.mono fun _ h => h.comp contDiffOn_fst hmX
  have hA₀' := hA₀.comp contDiffOn_fst hmX
  have hfields := mapCInfConvergenceOnCompacts_prodMk_of_eventually_smooth hX _ _ _ _
    hA' (mapCInfConvergence_const Prod.snd) hAc' hA₀' (Eventually.of_forall fun _ => contDiffOn_snd)
    contDiffOn_snd
  have hfc := hAc'.mono fun _ h => h.prodMk contDiffOn_snd
  have hf₀ := hA₀'.prodMk contDiffOn_snd
  have houter := mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo hX isOpen_univ _ _
    pullbackForm hfields hfc hf₀ pullbackForm.contDiff.contDiffOn (mapsTo_univ _ _)
  let args := fun n (q : ℝ × E) => ((τ n q, y n q.2), L n q.2)
  let ref := fun q : ℝ × E => ((t₀ q.2, y₀ q.2), L₀ q.2)
  let out := fun n (x : (ℝ × F) × (T →L[ℝ] F)) => pullbackForm (A n x.1, x.2)
  let out₀ := fun x : (ℝ × F) × (T →L[ℝ] F) => pullbackForm (A₀ x.1, x.2)
  have ha : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (args n) W := by
    filter_upwards [hinc, hLc'] with n h₁ h₂
    exact h₁.prodMk h₂
  have ho : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (out n) X := by
    filter_upwards [hfc] with n hn
    exact pullbackForm.contDiff.contDiffOn.comp hn (mapsTo_univ _ _)
  have h₀ : ContDiffOn ℝ ∞ out₀ X :=
    pullbackForm.contDiff.contDiffOn.comp hf₀ (mapsTo_univ _ _)
  have hmap : MapsTo ref W X := fun q hq => ⟨hm q.2 hq.2, mem_univ _⟩
  exact compose_on_compacts (a := args) (b := out) (a₀ := ref) (b₀ := out₀)
    hW hX hargs houter ha ho (hin₀.prodMk hL₀') h₀ hmap

end BryantBlueprint.SteadyTranslation
