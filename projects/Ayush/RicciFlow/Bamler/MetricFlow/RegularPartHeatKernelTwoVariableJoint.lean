/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelTwoVariableJets
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelZeroDim

/-!
# Joint smoothness of the heat kernel on the regular part

Journal Theorem 9.12(f), the smoothness of `K` on `{(x; y) ∈ R × R : 𝔱(x) > 𝔱(y)}` (proof
l.5124–5129), read in products of regular charts.

- `ChartCylinder.twoChart`: `K` in Euclidean chart coordinates of both variables, forward
  coordinates `w = (t, a)` of a regular chart `ψ` for the first variable and the reflected
  coordinates `z = (σ, b)` of a chart cylinder for the second.
- `ChartCylinder.contDiffOn_twoChart`: it is `C^∞` jointly, by the general criterion
  `contDiffOn_uncurry_of_partial_jets` applied to (a) smoothness in `z` (IC-30), (b) smoothness
  in `w` of every `z`-jet (module `RegularPartHeatKernelTwoVariableJets`), and (c) joint
  continuity of the `w`-derivatives of the `z`-jets (same module).
- `contMDiffOn_regularPartHeatKernel_chartProd`: **joint smoothness of `K`**, chart-wise: for
  regular charts `ψ` (first variable) and `φ` (second variable) and `T ∈ I`, the representation
  `((t, p), (s, q)) ↦ K(ψ(p, t); φ(q, s))` is `C^∞` on
  `{t ∈ openTimes ψ, s ∈ openTimes φ, s < t < T}`. In dimension `0` of `φ` the kernel is constant
  in `s` near the point (module `RegularPartHeatKernelZeroDim`) and smoothness in the first
  variable suffices.
-/

open Set Filter Topology Manifold Metric
open DifferentialGeometry DifferentialGeometry.Analysis.Schauder
open scoped Manifold ContDiff

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

open TwoVariableCalculus

namespace RegularChart

/-- Two functions on space-time with the same values on the slice of `ψ` at time `t` have the
same chart representation at time `t`. -/
theorem chartValue_congr_of_time (ψ : F.RegularChart) {H₁ H₂ : F.SpaceTime → ℝ} {t : ℝ}
    (p : ψ.Carrier)
    (h : ∀ ht : t ∈ ψ.times, H₁ (ψ.toSpaceTime (p, ⟨t, ht⟩)) = H₂ (ψ.toSpaceTime (p, ⟨t, ht⟩))) :
    ψ.chartValue H₁ t p = ψ.chartValue H₂ t p := by
  by_cases ht : t ∈ ψ.times
  · rw [ψ.chartValue_of_mem _ ht, ψ.chartValue_of_mem _ ht]
    exact h ht
  · simp only [chartValue, dite_eq_right ht]

end RegularChart

namespace ChartCylinder

variable (C : F.ChartCylinder)

/-- **The heat kernel in Euclidean chart coordinates of both variables**: at `w = (t, a)`
(forward Euclidean chart coordinates of a regular chart `ψ` at `p₀`) and `z = (σ, b)` (the
reflected coordinates of the cylinder `C`), the value `K(ψ(c⁻¹ a, t); φ(c'⁻¹ b, -σ))`. -/
def twoChart (ψ : F.RegularChart) (p₀ : ψ.Carrier) (w : ℝ × ψ.Coord)
    (z : ℝ × C.chart.Coord) : ℝ :=
  parabolicEuclideanChartRepresentation (𝓡 ψ.dim) p₀
    (ψ.chartValue fun x => Function.uncurry (C.rep x) z) w.1 w.2

/-- At a time of the chart interval of `ψ`, `twoChart` is the reflected chart representation of
`K(x; ·)` at the corresponding point `x`. -/
theorem twoChart_of_mem (ψ : F.RegularChart) (p₀ : ψ.Carrier) (w : ℝ × ψ.Coord)
    (hw : w.1 ∈ ψ.times) :
    C.twoChart ψ p₀ w = Function.uncurry (C.rep (ψ.toSpaceTime ((extChartAt (𝓡 ψ.dim) p₀).symm
      ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm w.2), ⟨w.1, hw⟩))) := by
  funext z
  exact ψ.chartValue_of_mem (fun x => Function.uncurry (C.rep x) z) hw _

/-- The `z`-jets of `twoChart` are the jet charts of module
`RegularPartHeatKernelTwoVariableJets`. -/
theorem iteratedFDeriv_twoChart (ψ : F.RegularChart) (p₀ : ψ.Carrier) (m : ℕ)
    (v : Fin m → ℝ × C.chart.Coord) (z : ℝ × C.chart.Coord) {w : ℝ × ψ.Coord}
    (hw : w.1 ∈ ψ.times) :
    iteratedFDeriv ℝ m (C.twoChart ψ p₀ w) z v = C.jetChart ψ p₀ m v z w.1 w.2 := by
  rw [C.twoChart_of_mem ψ p₀ w hw]
  exact (C.jetChart_of_mem ψ p₀ m v z hw w.2).symm

/-- **Joint smoothness in Euclidean chart coordinates** (journal proof of Theorem 9.12(f),
l.5124–5129). For admissible times `c ≤ d` of a regular chart `ψ` after the window of `C`, the
heat kernel is `C^∞` in `(w, z)` on `((c, d) × W) × (open core)`, `W` the Euclidean chart target:
(a) smoothness in `z` is IC-30's, (b) smoothness in `w` of every `z`-jet holds because the jets
are bounded heat flows, (c) continuity of the mixed derivatives `D_w^n D_z^m` comes from forward
chart estimates; `contDiffOn_uncurry_of_partial_jets` combines them. -/
theorem contDiffOn_twoChart (hI : I.OrdConnected) (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) {r : ℝ}
    (hr : r < C.radius) (ψ : F.RegularChart) (p₀ : ψ.Carrier) {c d : ℝ}
    (hc : c ∈ ψ.openTimes) (hd : d ∈ ψ.openTimes) (hτc : C.τ₂ < c) (hcd : c ≤ d) :
    ContDiffOn ℝ ∞ (Function.uncurry (C.twoChart ψ p₀))
      ((Ioo c d ×ˢ ψ.euclideanTarget p₀) ×ˢ C.openCore r) := by
  have hmemT : ∀ w ∈ Ioo c d ×ˢ ψ.euclideanTarget p₀, w.1 ∈ ψ.times := fun w hw =>
    (ψ.ordConnected_openTimes.out hc hd ⟨hw.1.1.le, hw.1.2.le⟩).1
  have hU : IsOpen (Ioo c d ×ˢ ψ.euclideanTarget p₀) :=
    isOpen_Ioo.prod (ψ.isOpen_euclideanTarget p₀)
  -- (b): smoothness in `w` of the `z`-jets
  have hw : ∀ m : ℕ, ∀ z ∈ C.openCore r, ContDiffOn ℝ ∞
      (fun w => iteratedFDeriv ℝ m (C.twoChart ψ p₀ w) z) (Ioo c d ×ˢ ψ.euclideanTarget p₀) := by
    intro m z hz
    refine contDiffOn_multilinear_of_apply fun v => ?_
    exact (C.contDiffOn_jetChart hI hIl hr ψ p₀ m v hz hc hd hτc hcd subset_rfl).congr
      fun w hw' => C.iteratedFDeriv_twoChart ψ p₀ m v z (hmemT w hw')
  refine contDiffOn_uncurry_of_partial_jets hU (C.isOpen_openCore r) ?_ hw ?_
  · -- (a): smoothness in `z`
    intro w hw'
    have hx : C.τ₂ < ((ψ.toSpaceTime ((extChartAt (𝓡 ψ.dim) p₀).symm
        ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm w.2),
          ⟨w.1, hmemT w hw'⟩)).time : ℝ) := hτc.trans hw'.1.1
    rw [C.twoChart_of_mem ψ p₀ w (hmemT w hw')]
    exact C.contDiffOn_rep_openCore hI hIl hr hx
  · -- (c): joint continuity of `D_w^n D_z^m`
    intro n m
    have := finiteDimensional_multilinear (E := ℝ × C.chart.Coord) (Y := ℝ) m
    refine continuousOn_multilinear_of_apply fun u => ?_
    refine continuousOn_multilinear_of_apply fun v => ?_
    have hcont := C.continuousOn_iteratedFDeriv_jetChart hI hIl hr ψ p₀ m v hc hd hτc n
    have hev : Continuous fun A : (ℝ × ψ.Coord) [×n]→L[ℝ] ℝ => A u := continuous_eval_const _
    refine (hev.comp_continuousOn hcont).congr ?_
    rintro ⟨w, z⟩ ⟨hw', hz⟩
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × C.chart.Coord) ℝ v
    have hloc : (ev ∘ fun w' => iteratedFDeriv ℝ m (C.twoChart ψ p₀ w') z) =ᶠ[𝓝 w]
        Function.uncurry (C.jetChart ψ p₀ m v z) := by
      filter_upwards [hU.mem_nhds hw'] with w'' hw''
      exact C.iteratedFDeriv_twoChart ψ p₀ m v z (hmemT w'' hw'')
    have hcomp : iteratedFDeriv ℝ n (Function.uncurry (C.jetChart ψ p₀ m v z)) w =
        ev.compContinuousMultilinearMap
          (iteratedFDeriv ℝ n (fun w' => iteratedFDeriv ℝ m (C.twoChart ψ p₀ w') z) w) := by
      rw [← (hloc.iteratedFDeriv ℝ n).eq_of_nhds]
      exact ev.iteratedFDeriv_comp_left ((hw m z hz).contDiffAt (hU.mem_nhds hw')) (by simp)
    change iteratedFDeriv ℝ n (fun w' => iteratedFDeriv ℝ m (C.twoChart ψ p₀ w') z) w u v =
      iteratedFDeriv ℝ n (Function.uncurry (C.jetChart ψ p₀ m v z)) w u
    rw [hcomp]
    rfl

/-- **Joint smoothness near a point, in a product of charts.** Let `C` be a chart cylinder in the
regular chart `φ = C.chart` of the second variable and `ψ` a regular chart of the first variable.
At `((t₀, p₀), (s₀, q₀))` with `t₀ ∈ openTimes ψ` after the window of `C` and before some
`T ∈ I`, `s₀` inside the window and `q₀` in the coordinate ball of the cylinder, the
representation `((t, p), (s, q)) ↦ K(ψ(p, t); φ(q, s))` is `C^∞`. -/
theorem contMDiffAt_chartValue_regularPartHeatKernel (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (ψ : F.RegularChart) {T : ℝ} (hT : T ∈ I)
    {t₀ s₀ : ℝ} {p₀ : ψ.Carrier} {q₀ : C.chart.Carrier} (ht : t₀ ∈ ψ.openTimes) (htT : t₀ < T)
    (hτt : C.τ₂ < t₀) (hs₀ : C.τ₀ < s₀) (hs₁ : s₀ < C.τ₁)
    (hq : q₀ ∈ (extChartAt (𝓡 C.chart.dim) C.center).source) {r : ℝ} (hr : r < C.radius)
    (hb : toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
      (extChartAt (𝓡 C.chart.dim) C.center q₀) ∈ ball C.ballCenter r) :
    ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 C.chart.dim))) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ψ.Carrier) × (ℝ × C.chart.Carrier) =>
        ψ.chartValue (fun x => C.chart.chartValue (F.regularPartHeatKernel x) q.2.1 q.2.2)
          q.1.1 q.1.2) ((t₀, p₀), (s₀, q₀)) := by
  -- admissible times `c < t₀ < d` of `ψ` after the window
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_openTimes_inter_Iio hI hIl ψ T hT) t₀
    ⟨ht, htT⟩
  have hmem : ∀ z : ℝ, |z - t₀| < ε → z ∈ ψ.openTimes := fun z hz =>
    (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)).1
  have hlo : t₀ - ε / 2 ∈ ψ.openTimes := hmem _ (by
    rw [show t₀ - ε / 2 - t₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith)
  have hd : t₀ + ε / 2 ∈ ψ.openTimes := hmem _ (by
    rw [show t₀ + ε / 2 - t₀ = ε / 2 by ring, abs_of_pos (by linarith)]; linarith)
  have hct : max (t₀ - ε / 2) ((C.τ₂ + t₀) / 2) < t₀ :=
    max_lt (show t₀ - ε / 2 < t₀ by linarith) (show (C.τ₂ + t₀) / 2 < t₀ by linarith)
  have hc : max (t₀ - ε / 2) ((C.τ₂ + t₀) / 2) ∈ ψ.openTimes :=
    ψ.ordConnected_openTimes.out hlo ht ⟨le_max_left _ _, hct.le⟩
  have hτc : C.τ₂ < max (t₀ - ε / 2) ((C.τ₂ + t₀) / 2) :=
    lt_of_lt_of_le (show C.τ₂ < (C.τ₂ + t₀) / 2 by linarith) (le_max_right _ _)
  have hsm := C.contDiffOn_twoChart hI hIl hr ψ p₀ hc hd hτc (by linarith)
  -- the chart coordinates `Θ`
  have hq' : q₀ ∈ (chartAt (EuclideanSpace ℝ (Fin C.chart.dim)) C.center).source := by
    rwa [extChartAt_source] at hq
  let Θ : (ℝ × ψ.Carrier) × (ℝ × C.chart.Carrier) → (ℝ × ψ.Coord) × (ℝ × C.chart.Coord) :=
    fun q => ((q.1.1, toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))
        (extChartAt (𝓡 ψ.dim) p₀ q.1.2)),
      (-q.2.1, toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
        (extChartAt (𝓡 C.chart.dim) C.center q.2.2)))
  have hΘmem : Θ ((t₀, p₀), (s₀, q₀)) ∈
      (Ioo (max (t₀ - ε / 2) ((C.τ₂ + t₀) / 2)) (t₀ + ε / 2) ×ˢ ψ.euclideanTarget p₀) ×ˢ
        C.openCore r := by
    refine ⟨⟨⟨hct, show t₀ < t₀ + ε / 2 by linarith⟩, ?_⟩, ⟨⟨?_, ?_⟩, hb⟩⟩
    · change (toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm
        (toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim)) (extChartAt (𝓡 ψ.dim) p₀ p₀)) ∈
          (extChartAt (𝓡 ψ.dim) p₀).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact mem_extChartAt_target p₀
    · change -C.τ₁ < -s₀
      linarith
    · change -s₀ < -C.τ₀
      linarith
  have hopen : IsOpen ((Ioo (max (t₀ - ε / 2) ((C.τ₂ + t₀) / 2)) (t₀ + ε / 2) ×ˢ
      ψ.euclideanTarget p₀) ×ˢ C.openCore r) :=
    (isOpen_Ioo.prod (ψ.isOpen_euclideanTarget p₀)).prod (C.isOpen_openCore r)
  have hG : ContDiffAt ℝ ∞ (Function.uncurry (C.twoChart ψ p₀)) (Θ ((t₀, p₀), (s₀, q₀))) :=
    hsm.contDiffAt (hopen.mem_nhds hΘmem)
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)) 𝓘(ℝ, ℝ × ψ.Coord) ∞
      (fun w : ℝ × ψ.Carrier => (w.1, toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))
        (extChartAt (𝓡 ψ.dim) p₀ w.2))) (t₀, p₀) :=
    contMDiffAt_fst.prodMk_space
      ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).contDiff.contDiffAt.comp_contMDiffAt
        ((contMDiffAt_extChartAt (x := p₀)).comp (t₀, p₀) contMDiffAt_snd))
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 C.chart.dim)) 𝓘(ℝ, ℝ × C.chart.Coord) ∞
      (fun w : ℝ × C.chart.Carrier => (-w.1, toEuclidean
        (E := EuclideanSpace ℝ (Fin C.chart.dim)) (extChartAt (𝓡 C.chart.dim) C.center w.2)))
      (s₀, q₀) :=
    ((contDiff_neg (𝕜 := ℝ) (F := ℝ)).contDiffAt.comp_contMDiffAt contMDiffAt_fst).prodMk_space
      ((toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).contDiff.contDiffAt.comp_contMDiffAt
        ((contMDiffAt_extChartAt' hq').comp (s₀, q₀) contMDiffAt_snd))
  have hΘ : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 C.chart.dim)))
      𝓘(ℝ, (ℝ × ψ.Coord) × (ℝ × C.chart.Coord)) ∞ Θ ((t₀, p₀), (s₀, q₀)) :=
    (h1.comp ((t₀, p₀), (s₀, q₀)) contMDiffAt_fst).prodMk_space
      (h2.comp ((t₀, p₀), (s₀, q₀)) contMDiffAt_snd)
  -- the representation agrees with `twoChart ∘ Θ` near the point
  have hψs : ∀ᶠ q : (ℝ × ψ.Carrier) × (ℝ × C.chart.Carrier) in 𝓝 ((t₀, p₀), (s₀, q₀)),
      q.1.2 ∈ (extChartAt (𝓡 ψ.dim) p₀).source :=
    (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source p₀).mem_nhds (mem_extChartAt_source p₀))
  have hφs : ∀ᶠ q : (ℝ × ψ.Carrier) × (ℝ × C.chart.Carrier) in 𝓝 ((t₀, p₀), (s₀, q₀)),
      q.2.2 ∈ (extChartAt (𝓡 C.chart.dim) C.center).source :=
    (continuous_snd.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source C.center).mem_nhds hq)
  have hev : (fun q : (ℝ × ψ.Carrier) × (ℝ × C.chart.Carrier) =>
      ψ.chartValue (fun x => C.chart.chartValue (F.regularPartHeatKernel x) q.2.1 q.2.2)
        q.1.1 q.1.2) =ᶠ[𝓝 ((t₀, p₀), (s₀, q₀))] Function.uncurry (C.twoChart ψ p₀) ∘ Θ := by
    filter_upwards [hψs, hφs] with q hq1 hq2
    have hfun : (fun x => Function.uncurry (C.rep x) (-q.2.1,
        toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
          (extChartAt (𝓡 C.chart.dim) C.center q.2.2))) =
        fun x => C.chart.chartValue (F.regularPartHeatKernel x) q.2.1 q.2.2 := by
      funext x
      change C.chart.chartValue (F.regularPartHeatKernel x) (-(-q.2.1))
        ((extChartAt (𝓡 C.chart.dim) C.center).symm
          ((toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))).symm
            (toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
              (extChartAt (𝓡 C.chart.dim) C.center q.2.2)))) = _
      rw [neg_neg, ContinuousLinearEquiv.symm_apply_apply,
        (extChartAt (𝓡 C.chart.dim) C.center).left_inv hq2]
    change _ = ψ.chartValue (fun x => Function.uncurry (C.rep x) (-q.2.1,
        toEuclidean (E := EuclideanSpace ℝ (Fin C.chart.dim))
          (extChartAt (𝓡 C.chart.dim) C.center q.2.2))) q.1.1
      ((extChartAt (𝓡 ψ.dim) p₀).symm ((toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim))).symm
        (toEuclidean (E := EuclideanSpace ℝ (Fin ψ.dim)) (extChartAt (𝓡 ψ.dim) p₀ q.1.2))))
    rw [hfun, ContinuousLinearEquiv.symm_apply_apply, (extChartAt (𝓡 ψ.dim) p₀).left_inv hq1]
  exact (hG.comp_contMDiffAt hΘ).congr_of_eventuallyEq hev

end ChartCylinder

/-- **Joint smoothness of the heat kernel on the regular part** (journal Theorem 9.12(f): `K` is
smooth on `{(x; y) ∈ R × R : 𝔱(x) > 𝔱(y)}`), chart-wise: for regular charts `ψ` (first variable)
and `φ` (second variable) of a metric flow over a left-open interval `I` and every `T ∈ I`, the
representation `((t, p), (s, q)) ↦ K(ψ(p, t); φ(q, s))` is `C^∞` on
`{t ∈ openTimes ψ, s ∈ openTimes φ, s < t < T}`. The cap `t < T ∈ I` only excludes a last time
of `I` (see `contMDiffOn_regularPartHeatKernel_left`). -/
theorem contMDiffOn_regularPartHeatKernel_chartProd (hI : I.OrdConnected)
    (hIl : ∀ t ∈ I, ∃ s ∈ I, s < t) (ψ φ : F.RegularChart) {T : ℝ} (hT : T ∈ I) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 ψ.dim)).prod (𝓘(ℝ, ℝ).prod (𝓡 φ.dim))) 𝓘(ℝ, ℝ) ∞
      (fun q : (ℝ × ψ.Carrier) × (ℝ × φ.Carrier) =>
        ψ.chartValue (fun x => φ.chartValue (F.regularPartHeatKernel x) q.2.1 q.2.2) q.1.1 q.1.2)
      {q | q.1.1 ∈ ψ.openTimes ∧ q.2.1 ∈ φ.openTimes ∧ q.2.1 < q.1.1 ∧ q.1.1 < T} := by
  rintro ⟨⟨t₀, p₀⟩, ⟨s₀, q₀⟩⟩ ⟨ht, hs, hst, htT⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  -- a time window around `s₀` before `t₀`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (isOpen_openTimes_inter_Iio hI hIl φ t₀ (ψ.times_subset ht.1)) s₀ ⟨hs, hst⟩
  have hmem : ∀ z : ℝ, |z - s₀| < ε → z ∈ φ.openTimes ∧ z < t₀ := fun z hz =>
    hball (by rw [Metric.mem_ball, Real.dist_eq]; exact hz)
  have h₀ := hmem (s₀ - ε / 2) (by
    rw [show s₀ - ε / 2 - s₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith)
  have h₂ := hmem (s₀ + ε / 2) (by
    rw [show s₀ + ε / 2 - s₀ = ε / 2 by ring, abs_of_pos (by linarith)]
    linarith)
  rcases Nat.eq_zero_or_pos φ.dim with h0 | hpos
  · -- dimension `0`: near the point `K(x; φ(q, s)) = K(x; φ(q₀, s₀ - ε/2))`
    have hy : φ.toSpaceTime (q₀, ⟨s₀ - ε / 2, h₀.1.1⟩) ∈ F.regularPart :=
      ⟨φ, h₀.1.2, _, rfl⟩
    have hopen : IsOpen ({t | t ∈ ψ.openTimes ∧
        (((φ.toSpaceTime (q₀, ⟨s₀ - ε / 2, h₀.1.1⟩)).time : ℝ)) < t ∧ t < T} ×ˢ
          (univ : Set ψ.Carrier)) := by
      refine IsOpen.prod ?_ isOpen_univ
      have hset : {t | t ∈ ψ.openTimes ∧
          (((φ.toSpaceTime (q₀, ⟨s₀ - ε / 2, h₀.1.1⟩)).time : ℝ)) < t ∧ t < T} =
          {t | t ∈ ψ.openTimes ∧ t < T} ∩ Ioi (s₀ - ε / 2) := by
        ext t
        simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi, RegularChart.toSpaceTime_time]
        tauto
      rw [hset]
      exact (isOpen_openTimes_inter_Iio hI hIl ψ T hT).inter isOpen_Ioi
    have hg := (contMDiffOn_regularPartHeatKernel_left hI hIl hy ψ hT).contMDiffAt
      (hopen.mem_nhds (show ((t₀, p₀) : ℝ × ψ.Carrier) ∈ _ from ⟨⟨ht, h₀.2, htT⟩, trivial⟩))
    refine (hg.comp ((t₀, p₀), (s₀, q₀)) contMDiffAt_fst).congr_of_eventuallyEq ?_
    have hsing : IsOpen ({q₀} : Set φ.Carrier) :=
      RicciFlow.Geometry.isOpen_singleton_of_eq_zero h0 q₀
    have e1 : ∀ᶠ q : (ℝ × ψ.Carrier) × (ℝ × φ.Carrier) in 𝓝 ((t₀, p₀), (s₀, q₀)), q.2.2 = q₀ :=
      ((continuous_snd.comp continuous_snd).continuousAt
        (x := ((t₀, p₀), (s₀, q₀)))).preimage_mem_nhds (hsing.mem_nhds (mem_singleton q₀))
    have e2 : ∀ᶠ q : (ℝ × ψ.Carrier) × (ℝ × φ.Carrier) in 𝓝 ((t₀, p₀), (s₀, q₀)),
        s₀ - ε / 2 < q.2.1 ∧ q.2.1 < s₀ + ε / 2 :=
      (continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show s₀ - ε / 2 < s₀ by linarith) (show s₀ < s₀ + ε / 2 by linarith))
    have e3 : ∀ᶠ q : (ℝ × ψ.Carrier) × (ℝ × φ.Carrier) in 𝓝 ((t₀, p₀), (s₀, q₀)),
        s₀ + ε / 2 < q.1.1 :=
      (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds (Ioi_mem_nhds h₂.2)
    filter_upwards [e1, e2, e3] with q hq1 hq2 hq3
    obtain ⟨⟨t, p⟩, ⟨s, q'⟩⟩ := q
    dsimp only at hq1 hq2 hq3
    change ψ.chartValue (fun x => φ.chartValue (F.regularPartHeatKernel x) s q') t p =
      ψ.chartValue (fun x => F.regularPartHeatKernel x (φ.toSpaceTime (q₀, ⟨s₀ - ε / 2, h₀.1.1⟩)))
        t p
    rw [hq1]
    refine ψ.chartValue_congr_of_time p fun hψt => ?_
    rw [chartValue_regularPartHeatKernel_eq_of_dim_eq_zero hI hIl φ h0
      (ψ.toSpaceTime (p, ⟨t, hψt⟩)) h₀.1 h₂.1 hq3 (by linarith) (τ := s) ⟨hq2.1.le, hq2.2.le⟩ q₀,
      φ.chartValue_of_mem _ h₀.1.1]
  · -- positive dimension: a chart cylinder around `(q₀, s₀)`
    have hW : IsOpen ((toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
        (extChartAt (𝓡 φ.dim) q₀).target) :=
      (isOpen_extChartAt_target q₀).preimage
        (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm.continuous
    have hc0 : toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim)) (extChartAt (𝓡 φ.dim) q₀ q₀) ∈
        (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
          (extChartAt (𝓡 φ.dim) q₀).target := by
      change (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm
        (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim)) (extChartAt (𝓡 φ.dim) q₀ q₀)) ∈
          (extChartAt (𝓡 φ.dim) q₀).target
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact mem_extChartAt_target q₀
    obtain ⟨ρ, hρ, hρball⟩ := Metric.isOpen_iff.1 hW _ hc0
    have hR : 0 < min (ρ / 2) 1 := lt_min (by linarith) one_pos
    have hRball : closedBall (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
        (extChartAt (𝓡 φ.dim) q₀ q₀)) (min (ρ / 2) 1) ⊆
        (toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))).symm ⁻¹'
          (extChartAt (𝓡 φ.dim) q₀).target :=
      (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ))).trans
        hρball
    let C : F.ChartCylinder :=
      { chart := φ, dim_pos := hpos, center := q₀,
        ballCenter := toEuclidean (E := EuclideanSpace ℝ (Fin φ.dim))
          (extChartAt (𝓡 φ.dim) q₀ q₀),
        radius := min (ρ / 2) 1, radius_pos := hR, radius_le_one := min_le_right _ _,
        closedBall_subset := hRball,
        τ₀ := s₀ - ε / 2, τ₁ := s₀ + ε / 4, τ₂ := s₀ + ε / 2,
        mem₀ := h₀.1, mem₂ := h₂.1, lt₀₁ := by linarith, lt₁₂ := by linarith }
    exact C.contMDiffAt_chartValue_regularPartHeatKernel hI hIl ψ hT (t₀ := t₀) (s₀ := s₀)
      (p₀ := p₀) (q₀ := q₀) ht htT h₂.2 (show s₀ - ε / 2 < s₀ by linarith)
      (show s₀ < s₀ + ε / 4 by linarith) (mem_extChartAt_source q₀)
      (half_lt_self hR) (mem_ball_self (half_pos hR))

end Bamler.MetricFlow

end
