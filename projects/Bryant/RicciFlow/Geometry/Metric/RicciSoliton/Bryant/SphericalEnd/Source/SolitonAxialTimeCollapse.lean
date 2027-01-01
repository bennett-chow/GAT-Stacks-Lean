/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothPostcomposition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Parameter

/-! # Collapsing parabolic time along a fixed-length translated steady band -/
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace BryantBlueprint.SteadyTranslation
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Calculus.Compactness
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Simultaneous moving-argument composition, using eventual smoothness and the
limit's image condition. This permits arbitrarily large translated compact bands. -/
theorem compose_on_compacts {U : Set E} {V : Set F} (hU : IsOpen U) (hV : IsOpen V)
    {a : ℕ → E → F} {b : ℕ → F → G} {a₀ : E → F} {b₀ : F → G}
    (ha : MapCInfConvergenceOnCompacts U a a₀) (hb : MapCInfConvergenceOnCompacts V b b₀)
    (hac : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (a n) U)
    (hbc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (b n) V)
    (ha₀ : ContDiffOn ℝ ∞ a₀ U) (hb₀ : ContDiffOn ℝ ∞ b₀ V) (hm : MapsTo a₀ U V) :
    MapCInfConvergenceOnCompacts U (fun n x => b n (a n x)) (fun x => b₀ (a₀ x)) := by
  intro K hK hKU p
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  have hmaps := ha.eventually_mapsTo hL hLU (ha₀.continuousOn.mono hLU) hV (hm.mono_left hLU)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hac.and hbc).and hmaps)
  have hsub : interior L ⊆ U := interior_subset.trans hLU
  have hloc : MapCInfConvergenceOnCompacts (interior L) a a₀ :=
    fun C hC hCL => ha C hC (hCL.trans hsub)
  have ha' := (mapCInfConvergenceOnCompacts_shift_iff (interior L) a a₀ N).mpr hloc
  have hb' := (mapCInfConvergenceOnCompacts_shift_iff V b b₀ N).mpr hb
  have hcomp := ha'.comp isOpen_interior hV hb'
    (fun n => (hN (n + N) (by omega)).1.1.mono hsub) (ha₀.mono hsub)
    (fun n => (hN (n + N) (by omega)).1.2) hb₀ (hm.mono_left hsub)
    (fun n => ((hN (n + N) (by omega)).2).mono_left interior_subset)
  have hout := (mapCInfConvergenceOnCompacts_shift_iff (interior L)
    (fun n x => b n (a n x)) (fun x => b₀ (a₀ x)) N).mp hcomp
  exact hout K hK hKL p

/-- On every fixed finite part of the translated tube, all mixed axial and
spatial derivatives of the canonical stage coefficient at `t₀ + dᵢ*s` converge
to the coefficient on the single time slice `t₀`. Only a neighborhood of that
slice in the original parabolic chart is needed. -/
theorem collapse_parabolic_time [FiniteDimensional ℝ F]
    {U : Set E} {V : Set (ℝ × F)} (hU : IsOpen U) (hV : IsOpen V)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) (t₀ : ℝ)
    {y : E → F} (hy : ContDiffOn ℝ ∞ y U) (hm : ∀ x ∈ U, (t₀, y x) ∈ V)
    {A : ℕ → ℝ × F → G} {A₀ : ℝ × F → G} (hA : MapCInfConvergenceOnCompacts V A A₀)
    (hAc : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (A n) V) (hA₀ : ContDiffOn ℝ ∞ A₀ V) :
    MapCInfConvergenceOnCompacts (univ ×ˢ U)
      (fun n (q : ℝ × E) => A n (t₀ + d n * q.1, y q.2))
      (fun (q : ℝ × E) => A₀ (t₀, y q.2)) := by
  have hD : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hys : ContDiffOn ℝ ∞ (fun q : ℝ × E => y q.2) (univ ×ˢ U) :=
    hy.comp contDiffOn_snd fun _ hq => hq.2
  have hparam := mapCInfConvergenceOnCompacts_of_tendsto_parameter (A := univ)
    (G := fun (r : ℝ) (q : ℝ × E) => (t₀ + r * q.1, y q.2)) hD
    ((contDiffOn_const.add (contDiffOn_fst.mul contDiffOn_snd.fst)).prodMk
      (hys.comp contDiffOn_snd fun _ hq => hq.2)) d (fun _ => mem_univ _) (mem_univ 0) hd
  have h := compose_on_compacts hD hV hparam hA
    (Eventually.of_forall fun n => (contDiffOn_const.add
      (contDiffOn_const.mul contDiffOn_fst)).prodMk hys) hAc
    ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)).prodMk hys)
    hA₀ (fun q hq => by simpa using hm q.2 hq.2)
  simpa only [zero_mul, add_zero] using h

end BryantBlueprint.SteadyTranslation
