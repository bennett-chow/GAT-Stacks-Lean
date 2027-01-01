import Continuation.SignatureInhomogeneousHodge.Graph
import Continuation.SignatureInhomogeneousHodge.SmoothInput
import Continuation.SignatureHigherInterior.Resolvent
import Continuation.SignatureHaarSobolev.Smooth
import Continuation.SignatureNativeInteriorH2.Resolvent

/-! Geometric interior regularity on the full Hodge graph with inhomogeneous source. -/
noncomputable section
open Bundle MeasureTheory Set TopologicalSpace TauCeti DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

variable (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain)
  (a : M) {K : Set M} (hK : IsCompact K)
  (ha : K ⊆ (trivializationAt Eucl[ι] (TangentSpace I) a).baseSet)
  (Ω : Opens Eucl[ι]) (hΩ : (Ω : Set Eucl[ι]) ⊆ (extChartAt (H := H) (M := M) I a) '' K)

private theorem exists_Wkp_hodgeDomain_observation_add_two
    (hSource : ∀ (V : Opens Eucl[ι]), IsCompact (closure (V : Set Eucl[ι])) →
      closure (V : Set Eucl[ι]) ⊆ Ω → ∀ (Q : Tensor0SField ∞ 2 (I := I) (M := M)) (m : ℕ),
        ∃ w : Wkp (Module.finBasis ℝ Eucl[ι]).addHaar V 2 m,
          Wkp.value m w =ᵐ[(Module.finBasis ℝ Eucl[ι]).addHaar.restrict V]
            tensorL2ChartObservation g Q a hK ha Ω hΩ (hodgeLaplacianTwoFormL2 g u))
    (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
      tensorL2ChartObservation g Q a hK ha Ω hΩ
    ∀ (V : Opens Eucl[ι]), IsCompact (closure (V : Set Eucl[ι])) → closure (V : Set Eucl[ι]) ⊆ Ω →
      ∀ Q, ∃ z : Wkp μ V 2 (m + 2), Wkp.value (m + 2) z =ᵐ[μ.restrict V] T Q v := by
  let v : (tensorL2AlternatingProjection g 2).range := u
  let s := hodgeLaplacianTwoFormL2 g u
  let f := (v : TensorL2 0 2 g) - tensorL2TwoFormCurvaturePotential g v + s
  let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
  let T := fun Q : Tensor0SField ∞ 2 (I := I) (M := M) =>
    tensorL2ChartObservation g Q a hK ha Ω hΩ
  have hR : tensorResolventL2 g 0 2 f = (v : TensorL2 0 2 g) :=
    hodgeDomain_eq_tensorResolventL2 g u
  dsimp only
  induction m with
  | zero =>
    intro V hV hVΩ B
    obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
    let U : Opens Eucl[ι] := ⟨U₀, hUo⟩
    obtain ⟨z, hz⟩ := exists_W22_rough_resolvent_observation g B f a hK ha Ω U V hΩ hU
      subset_closure hUΩ hV hVU
    refine ⟨z, ?_⟩
    simpa only [Wkp.value_succ 1, Wkp.value_one, hR] using hz
  | succ m ih =>
    intro V hV hVΩ B
    obtain ⟨U₀, hUo, hVU, hUΩ, hU⟩ := exists_open_between_and_isCompact_closure hV Ω.isOpen hVΩ
    let U : Opens Eucl[ι] := ⟨U₀, hUo⟩
    have hSol (Q : Tensor0SField ∞ 2 (I := I) (M := M)) :
        ∃ z : Wkp μ U 2 ((m + 1) + 1), Wkp.value ((m + 1) + 1) z =ᵐ[μ.restrict U]
          T Q (tensorResolventL2 g 0 2 f) := by
      rw [hR]
      exact ih U hU hUΩ Q
    have hInput : ∃ z : Wkp μ U 2 (m + 1), Wkp.value (m + 1) z =ᵐ[μ.restrict U] T B f := by
      let C := B - curvaturePotentialTest g B
      obtain ⟨z, hz⟩ := ih U hU hUΩ C
      obtain ⟨w, hw⟩ := hSource U hU hUΩ B (m + 1)
      let r := Wkp.lowerOrder (m + 1) z
      have hr : Wkp.value (m + 1) r =ᵐ[μ.restrict U] T C v := hz
      let P [MeasurableSpace Eucl[ι]] [BorelSpace Eucl[ι]] (ν : Measure Eucl[ι])
          [ν.IsAddHaarMeasure] : Prop :=
        (T B f : Eucl[ι] → ℝ) =ᵐ[ν.restrict U] fun y => T C v y + T B s y
      have hP : P μ := (Smoothability.finBasisHaar_borel_iff @P).mp (by
        let : MeasurableSpace Eucl[ι] := borel Eucl[ι]
        let : BorelSpace Eucl[ι] := ⟨rfl⟩
        have he : T B f = T C v + T B s := hodgeDomain_roughForcing_observation g u B a hK ha Ω hΩ
        change (T B f : Eucl[ι] → ℝ) =ᵐ[_] _
        rw [he]
        exact ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hUΩ)
          (Lp.coeFn_add (T C v) (T B s)))
      refine ⟨r + w, ?_⟩
      rw [Wkp.value_add]
      filter_upwards [Lp.coeFn_add (Wkp.value (m + 1) r) (Wkp.value (m + 1) w),
        hr, hw, hP] with y hy hyr hyw hyp
      exact (hy.trans (congrArg₂ (· + ·) hyr hyw)).trans hyp.symm
    obtain ⟨z, hz⟩ := exists_Wkp_rough_resolvent_observation (m + 1) g B f a hK ha Ω U V
      hΩ hU hUΩ hV hVU hInput hSol
    exact ⟨z, hR ▸ hz⟩

/-- On the actual Hodge domain, local Sobolev regularity of every order of the observed
inhomogeneous source gives every Sobolev order for the observed solution on inner patches. -/
theorem exists_Wkp_hodgeDomain_observation
    (hSource : ∀ (V : Opens Eucl[ι]), IsCompact (closure (V : Set Eucl[ι])) →
      closure (V : Set Eucl[ι]) ⊆ Ω → ∀ (Q : Tensor0SField ∞ 2 (I := I) (M := M)) (m : ℕ),
        ∃ w : Wkp (Module.finBasis ℝ Eucl[ι]).addHaar V 2 m,
          Wkp.value m w =ᵐ[(Module.finBasis ℝ Eucl[ι]).addHaar.restrict V]
            tensorL2ChartObservation g Q a hK ha Ω hΩ (hodgeLaplacianTwoFormL2 g u))
    (V : Opens Eucl[ι]) (hV : IsCompact (closure (V : Set Eucl[ι])))
    (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω)
    (B : Tensor0SField ∞ 2 (I := I) (M := M)) (m : ℕ) :
    let μ := (Module.finBasis ℝ Eucl[ι]).addHaar
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    ∃ z : Wkp μ V 2 m, Wkp.value m z =ᵐ[μ.restrict V]
      tensorL2ChartObservation g B a hK ha Ω hΩ v := by
  have h := fun n => exists_Wkp_hodgeDomain_observation_add_two g u a hK ha Ω hΩ hSource n V
    hV hVΩ B
  rcases m with _ | m
  · obtain ⟨z, hz⟩ := h 0
    exact ⟨Wkp.lowerOrder 0 (Wkp.lowerOrder 1 z), hz⟩
  · rcases m with _ | m
    · obtain ⟨z, hz⟩ := h 0
      exact ⟨Wkp.lowerOrder 1 z, hz⟩
    · exact h m

/-- With a genuine smooth two-form as Hodge source, every ordered observation of the full
closed-domain solution has a smooth local scalar representative. -/
theorem exists_smooth_hodgeDomain_observation_of_smooth_source
    (s : DifferentialForm I M 2)
    (hs : hodgeLaplacianTwoFormL2 g u = smoothFormToAlternatingL2 g 2 s)
    (V : Opens Eucl[ι]) (hV : IsCompact (closure (V : Set Eucl[ι])))
    (hVΩ : closure (V : Set Eucl[ι]) ⊆ Ω) (B : Tensor0SField ∞ 2 (I := I) (M := M)) :
    let v : TensorL2 0 2 g := (u : (tensorL2AlternatingProjection g 2).range)
    ∃ h : Eucl[ι] → ℝ, ContDiffOn ℝ ∞ h V ∧
      (tensorL2ChartObservation g B a hK ha Ω hΩ v : Eucl[ι] → ℝ)
        =ᵐ[(Module.finBasis ℝ Eucl[ι]).addHaar.restrict V] h := by
  apply Smoothability.exists_contDiffOn_ae_eq_of_forall_Wkp_finBasisHaar
  intro m
  apply exists_Wkp_hodgeDomain_observation g u a hK ha Ω hΩ _ V hV hVΩ B m
  intro U hU hUΩ Q n
  rw [hs, smoothFormToAlternatingL2_coe]
  exact exists_Wkp_smoothCcTensor_chartObservation g Q (smoothFormToTensor g s)
    a hK ha Ω U hΩ hU hUΩ n

end IndexTheory.Analysis
