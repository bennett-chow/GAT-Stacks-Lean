import IndexTheory.FredholmOrientation.ActualField
import IndexTheory.Index.ContinuousOrbitPhaseOrientation
import IndexTheory.Index.RegularFredholmKernelBundle
import Mathlib.Tactic.Linter

/-! Construct the whole actual phase-kernel bundle and its continuous
orientation after cancelling the same positive orbit direction. No phase
bundle or phase orientation is supplied by the caller. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.OrbitCancelledField

open Module Bundle IndexTheory.Index
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology

variable {B E F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The finite basis specified by an actual bounded model equivalence. -/
def modelBasis {n : ℕ} (A : E →L[ℝ] F) (e : (Fin n → ℝ) ≃L[ℝ] A.ker) :
    Basis (Fin n) ℝ A.ker := Basis.ofEquivFun e.symm.toLinearEquiv

/-- On a nonempty base, the target bundle, rank, canonical index ordering,
and continuous positively cancelled orientation are all outputs. -/
theorem construct
    (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
    (hA : Continuous A) (hL : Continuous L) (hw : Continuous w)
    (hFred : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
    (hAw : ∀ b, A b (w b) = 0) (hLw : ∀ b, L b (w b) ≠ 0)
    (ind : ℤ) {m : ℕ}
    (ZS : VectorBundleCore ℝ B (Fin m → ℝ) B)
    (HS : ZS.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal A)
    (eS : ∀ b, (Fin m → ℝ) ≃L[ℝ] (A b).ker)
    (hSe : ∀ b v, (HS ⟨b, v⟩).val.2 = (eS b v : E))
    (hSbase : ∀ z, (HS z).val.1 = z.1)
    (hrank : ∀ _b : B, (m : ℤ) = ind)
    (o : ∀ b, Orientation ℝ (A b).ker (Fin m))
    (ho : Continuous (GivenKernelOrientationSection.sectionRay A ZS eS (by simp) o))
    (b₀ : B) :
    ∃ n : ℕ, ∃ ZK : VectorBundleCore ℝ B (Fin n → ℝ) B,
    ∃ HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal (fun b => (A b).prod (L b)),
    ∃ eK : ∀ b, (Fin n → ℝ) ≃L[ℝ] ((A b).prod (L b)).ker,
    ∃ σ : Fin 1 ⊕ Fin n ≃ Fin m,
      (∀ b v, (HK ⟨b, v⟩).val.2 = (eK b v : E)) ∧
      (∀ z, (HK z).val.1 = z.1) ∧
      (n : ℤ) = ind - 1 ∧ 1 + n = m ∧
      (∀ h : 1 + n = m, σ = finSumFinEquiv.trans (finCongr h)) ∧
      Continuous (GivenKernelOrientationSection.sectionRay (fun b => (A b).prod (L b))
        ZK eK (by simp) (fun b => OrbitPhaseOrientation.orientation (A b) (L b) (w b)
          (hAw b) (hLw b) (modelBasis _ (eK b)) σ (o b))) := by
  let D := fun b => (A b).prod (L b)
  have hD : Continuous D := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (hA.prodMk hL)
  have hregular (b : B) : (D b).IsFredholm ∧ Function.Surjective (D b) :=
    OrbitPhaseRegularity.regular (A b) (L b) (w b) (hFred b) (hreg b) (hAw b) (hLw b)
  have hi (b : B) : (A b).toLinearMap.index = ind := by
    rw [LinearMap.index_of_surjective (hreg b), ← (eS b).toLinearEquiv.finrank_eq]
    simpa using hrank b
  have hidx (b : B) : (D b).toLinearMap.index = ind - 1 :=
    (OrbitPhaseRegularity.index (A b) (L b) (w b) (hFred b) (hreg b) (hAw b) (hLw b)).trans
      (by rw [hi b])
  obtain ⟨n, ZK, HK, eK, hKe, hKbase, hn⟩ :=
    RegularFredholmKernelBundle.of_family D hD (fun b => (hregular b).1)
      (fun b => (hregular b).2) (ind - 1) hidx
  have hnm : 1 + n = m := by
    have hm := hrank b₀
    have hk := (hn b₀).2
    omega
  let σ := finSumFinEquiv.trans (finCongr hnm)
  refine ⟨n, ZK, HK, eK, σ, hKe, hKbase, (hn b₀).2, hnm, (fun _ => rfl), ?_⟩
  exact ContinuousOrbitPhaseOrientation.continuous_phase A L w hA hL hw hFred hreg hAw hLw
    ZK eK HK hKbase hKe ZS eS HS hSbase hSe (by simp) (by simp)
    (fun b => modelBasis _ (eK b)) σ o ho

/-- The exact consumer field after the one-dimensional orbit cancellation.
Empty bases remain allowed, with no spurious rank or positivity restriction. -/
theorem of_field
    (A : B → E →L[ℝ] F) (L : B → E →L[ℝ] ℝ) (w : B → E)
    (hA : Continuous A) (hL : Continuous L) (hw : Continuous w)
    (hFred : ∀ b, (A b).IsFredholm) (hreg : ∀ b, Function.Surjective (A b))
    (hAw : ∀ b, A b (w b) = 0) (hLw : ∀ b, L b (w b) ≠ 0)
    (ind : ℤ) (hfield : ActualField.Exists A ind) :
    ActualField.Exists (fun b => (A b).prod (L b)) (ind - 1) := by
  cases isEmpty_or_nonempty B with
  | inl hb =>
    let := hb
    exact ActualField.of_empty _ _
  | inr hb =>
    obtain ⟨m, ZS, HS, eS, o, hSe, hSbase, hrank, ho⟩ := hfield
    obtain ⟨n, ZK, HK, eK, σ, hKe, hKbase, hn, _, _, hc⟩ :=
      construct A L w hA hL hw hFred hreg hAw hLw ind ZS HS eS hSe hSbase hrank o ho hb.some
    exact ⟨n, ZK, HK, eK,
      (fun b => OrbitPhaseOrientation.orientation (A b) (L b) (w b)
        (hAw b) (hLw b) (modelBasis _ (eK b)) σ (o b)),
      hKe, hKbase, (fun _ => hn), hc⟩

end IndexTheory.FredholmOrientation.OrbitCancelledField

#lint- only unusedArguments simpNF checkType synTaut
