import IndexTheory.Index.OrientationTransferNaturality
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.OrientationFrameNaturality
open Module
variable {K K' U L L' W : Type*}
  [AddCommGroup K] [Module ℝ K] [AddCommGroup K'] [Module ℝ K']
  [AddCommGroup U] [Module ℝ U] [AddCommGroup L] [Module ℝ L]
  [AddCommGroup L'] [Module ℝ L'] [AddCommGroup W] [Module ℝ W]

/-- The actual orientation index and linear coordinate maps commute. -/
theorem map_reindex {ι ι' : Type*} (e : K ≃ₗ[ℝ] K') (j : ι ≃ ι')
    (o : Orientation ℝ K ι) :
    Orientation.reindex ℝ K' j (Orientation.map ι e o) =
      Orientation.map ι' e (Orientation.reindex ℝ K j o) := by
  induction o using Module.Ray.ind with | h g hg => rfl

variable {ι κ ν ω : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω]

/-- Exact frame naturality of relative determinant cancellation when the
real kernel and complex reference coordinates both vary. All supplied bases
are transported by genuine maps, with the same finite index convention. -/
theorem transfer_coordinates (b : Basis ι ℝ K) (u : Basis κ ℝ U)
    (l : Basis ν ℝ L) (w : Basis ω ℝ W)
    (k : K ≃ₗ[ℝ] K') (f : L ≃ₗ[ℝ] L')
    (e : (K × U) ≃ₗ[ℝ] (L × W)) (e' : (K' × U) ≃ₗ[ℝ] (L' × W))
    (j : (ι ⊕ κ) ≃ (ν ⊕ ω))
    (he : (k.prodCongr (LinearEquiv.refl ℝ U)).trans e' =
      e.trans (f.prodCongr (LinearEquiv.refl ℝ W)))
    (o : Orientation ℝ K ι) :
    OrientationFactorCancellation.stableOrientationTransfer (b.map k) u (l.map f) w e' j
      (Orientation.map ι k o) =
      OrientationFactorCancellation.stableOrientationTransfer b u l w e j o := by
  have hi (p : Orientation ℝ (K × U) (ι ⊕ κ)) :
      Orientation.map (ι ⊕ κ) e'
        (Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U)) p) =
      Orientation.map (ι ⊕ κ) (f.prodCongr (LinearEquiv.refl ℝ W))
        (Orientation.map (ι ⊕ κ) e p) := by
    change ((Orientation.map (ι ⊕ κ) (k.prodCongr (LinearEquiv.refl ℝ U))).trans
      (Orientation.map (ι ⊕ κ) e')) p =
      ((Orientation.map (ι ⊕ κ) e).trans
        (Orientation.map (ι ⊕ κ) (f.prodCongr (LinearEquiv.refl ℝ W)))) p
    rw [StableOrientationChoice.orientation_map_trans,StableOrientationChoice.orientation_map_trans,he]
  have hswap : (f.prodCongr (LinearEquiv.refl ℝ W)).trans (LinearEquiv.prodComm ℝ L' W) =
      (LinearEquiv.prodComm ℝ L W).trans ((LinearEquiv.refl ℝ W).prodCongr f) := by
    apply LinearEquiv.ext
    intro v
    rfl
  have hc (p : Orientation ℝ (L × W) (ω ⊕ ν)) :
      Orientation.map (ω ⊕ ν) (LinearEquiv.prodComm ℝ L' W)
        (Orientation.map (ω ⊕ ν) (f.prodCongr (LinearEquiv.refl ℝ W)) p) =
      Orientation.map (ω ⊕ ν) ((LinearEquiv.refl ℝ W).prodCongr f)
        (Orientation.map (ω ⊕ ν) (LinearEquiv.prodComm ℝ L W) p) := by
    change ((Orientation.map (ω ⊕ ν) (f.prodCongr (LinearEquiv.refl ℝ W))).trans
      (Orientation.map (ω ⊕ ν) (LinearEquiv.prodComm ℝ L' W))) p =
      ((Orientation.map (ω ⊕ ν) (LinearEquiv.prodComm ℝ L W)).trans
        (Orientation.map (ω ⊕ ν) ((LinearEquiv.refl ℝ W).prodCongr f))) p
    rw [StableOrientationChoice.orientation_map_trans,StableOrientationChoice.orientation_map_trans,hswap]
  have hout (p : Orientation ℝ (W × L) (ω ⊕ ν)) :
      OrientationFactorCancellation.cancelOrientation w (l.map f)
        (Orientation.map (ω ⊕ ν) ((LinearEquiv.refl ℝ W).prodCongr f) p) =
      OrientationFactorCancellation.cancelOrientation w l p := by
    have hw : w.map (LinearEquiv.refl ℝ W) = w := by ext i; rfl
    have h := OrientationTransferNaturality.cancel_natural w l (LinearEquiv.refl ℝ W) f p
    rw [hw] at h
    simpa using h
  unfold OrientationFactorCancellation.stableOrientationTransfer
  simp only [Equiv.trans_apply]
  rw [OrientationTransferNaturality.expand_natural,hi]
  simp only [map_reindex]
  rw [hc,hout]
end IndexTheory.Index.OrientationFrameNaturality
#lint- only unusedArguments simpNF synTaut
