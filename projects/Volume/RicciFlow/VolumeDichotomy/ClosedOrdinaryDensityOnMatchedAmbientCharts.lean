/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalNashFromNormalizedLaw

/-! # The exceptional zero set on ambient matched regular domains -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Bamler Bamler.MetricFlow
open scoped Topology ENNReal
namespace RicciFlow.VolumeDichotomy
universe u
private local instance {M : Type*} [TopologicalSpace M] (U : Opens M) : MeasurableSpace U := borel U

/-- The native transition density is positive almost everywhere on every
measurable piece contained in a regular chart image, including its boundary. -/
theorem closedRegularChart_ambient_kernel_pos_ae_on_piece {I : Set ℝ} {F : MetricFlow.{u} I}
    (A : F.RegularChart) (hI : I.OrdConnected) (past : ∀ t ∈ I, ∃ s ∈ I, s < t)
    {s : ℝ} (hs : s ∈ A.openTimes) (X : F.SpaceTime) (prior : s < X.time)
    (U : Opens A.Carrier) [SigmaCompactSpace U] :
    let t : I := ⟨s,A.times_subset hs.1⟩
    let e := A.slice ⟨s,hs.1⟩ ∘ (Subtype.val : U → A.Carrier)
    let μ := F.kernel t X.time prior.le X.point
    ∀ S ⊆ range e, ∀ᵐ x ∂μ.restrict S, 0 < F.regularPartHeatKernel X ⟨t,x⟩ := by
  intro t e μ S sub
  let k (x : F.Slice t) := F.regularPartHeatKernel X ⟨t,x⟩
  have emb := (closedRegularChart_native_open_domain_kernel_density A hI past hs X prior U).2.1
  have localPos := closedRegularChart_ordinary_kernel_pos_ae A hI past hs X prior U
  have good : ∀ᵐ x ∂(μ.comap e).map e, 0 < k x :=
    (ae_map_iff emb.measurable.aemeasurable
      (measurableSet_lt measurable_const (closedSlice_measurable_ordinary_kernel hI past X t))).mpr
      localPos
  rw [emb.map_comap] at good
  exact ae_mono (Measure.restrict_mono_set μ sub) good

/-- A property holding almost everywhere on each member of each countable
family holds on the whole space when the omitted masses tend to zero. -/
theorem closedHeatLaw_ae_of_exhausting_chart_families {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    (S : (n : ℕ) → ι n → Set X) (meas : ∀ n i, MeasurableSet (S n i))
    (loss : Tendsto (fun n => μ (⋃ i, S n i)ᶜ) atTop (𝓝 0)) (p : X → Prop)
    (each : ∀ n i, ∀ᵐ x ∂μ.restrict (S n i), p x) :
    ∀ᵐ x ∂μ, p x := by
  apply ae_iff.mpr
  refine le_antisymm ?_ zero_le
  apply ge_of_tendsto' loss
  intro n
  apply measure_mono_ae
  have all : ∀ᵐ x ∂μ, ∀ i, x ∈ S n i → p x := ae_all_iff.mpr
    (fun i => (ae_restrict_iff' (meas n i)).mp (each n i))
  filter_upwards [all] with x hx bad covered
  obtain ⟨i,hi⟩ := mem_iUnion.mp covered
  exact bad (hx i hi)

end RicciFlow.VolumeDichotomy
