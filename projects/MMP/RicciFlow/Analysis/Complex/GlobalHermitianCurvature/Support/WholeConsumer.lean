/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.GenuineModels

/-! The whole family has independent model, manifold, original fibre and pullback universes.
Exact original/native namespace copies are compared as whole function values. -/
noncomputable section
universe uE uM uF uV uW uA uE' uN
namespace HermitianLineCurvatureOriginal
/-- All six geometric producers and all eight genuine models. -/
def CompleteFamily : Prop := WholeGeometricFamily.{uE,uM,uF,uV,uW,uA,uE',uN} ∧
  ConsumerFamily.{uE,uM}
end HermitianLineCurvatureOriginal
namespace HermitianLineCurvatureNative
/-- All six geometric producers and all eight genuine models. -/
def CompleteFamily : Prop := WholeGeometricFamily.{uE,uM,uF,uV,uW,uA,uE',uN} ∧
  ConsumerFamily.{uE,uM}
end HermitianLineCurvatureNative
namespace HermitianCurvatureCorrespondence
/-- Exact whole-function original/native correspondence for CanonicalContract. -/
theorem CanonicalContract_identity : @HermitianLineCurvatureOriginal.CanonicalContract =
    @HermitianLineCurvatureNative.CanonicalContract := rfl
/-- Exact whole-function original/native correspondence for BinaryContract. -/
theorem BinaryContract_identity : @HermitianLineCurvatureOriginal.BinaryContract =
    @HermitianLineCurvatureNative.BinaryContract := rfl
/-- Exact whole-function original/native correspondence for PowerContract. -/
theorem PowerContract_identity : @HermitianLineCurvatureOriginal.PowerContract =
    @HermitianLineCurvatureNative.PowerContract := rfl
/-- Exact whole-function original/native correspondence for ScalingRootContract. -/
theorem ScalingRootContract_identity : @HermitianLineCurvatureOriginal.ScalingRootContract =
    @HermitianLineCurvatureNative.ScalingRootContract := rfl
/-- Exact whole-function original/native correspondence for QuotientContract. -/
theorem QuotientContract_identity : @HermitianLineCurvatureOriginal.QuotientContract =
    @HermitianLineCurvatureNative.QuotientContract := rfl
/-- Exact whole-function original/native correspondence for PullbackContract. -/
theorem PullbackContract_identity : @HermitianLineCurvatureOriginal.PullbackContract =
    @HermitianLineCurvatureNative.PullbackContract := rfl
/-- Exact whole-function original/native correspondence for WholeGeometricFamily. -/
theorem WholeGeometricFamily_identity :
    @HermitianLineCurvatureOriginal.WholeGeometricFamily.{uE,uM,uF,uV,uW,uA,uE',uN} =
    @HermitianLineCurvatureNative.WholeGeometricFamily.{uE,uM,uF,uV,uW,uA,uE',uN} := rfl
/-- Exact whole-function original/native correspondence for GaussianModel. -/
theorem GaussianModel_identity : @HermitianLineCurvatureOriginal.GaussianModel =
    @HermitianLineCurvatureNative.GaussianModel := rfl
/-- Exact whole-function original/native correspondence for BinaryModel. -/
theorem BinaryModel_identity : @HermitianLineCurvatureOriginal.BinaryModel =
    @HermitianLineCurvatureNative.BinaryModel := rfl
/-- Exact whole-function original/native correspondence for PowerModel. -/
theorem PowerModel_identity : @HermitianLineCurvatureOriginal.PowerModel =
    @HermitianLineCurvatureNative.PowerModel := rfl
/-- Exact whole-function original/native correspondence for ScaleRootModel. -/
theorem ScaleRootModel_identity : @HermitianLineCurvatureOriginal.ScaleRootModel =
    @HermitianLineCurvatureNative.ScaleRootModel := rfl
/-- Exact whole-function original/native correspondence for FactorMapSmooth. -/
theorem FactorMapSmooth_identity : @HermitianLineCurvatureOriginal.FactorMapSmooth =
    @HermitianLineCurvatureNative.FactorMapSmooth := rfl
/-- Exact whole-function original/native correspondence for FactorModel. -/
theorem FactorModel_identity : @HermitianLineCurvatureOriginal.FactorModel =
    @HermitianLineCurvatureNative.FactorModel := rfl
/-- Exact whole-function original/native correspondence for PullbackModel. -/
theorem PullbackModel_identity : @HermitianLineCurvatureOriginal.PullbackModel =
    @HermitianLineCurvatureNative.PullbackModel := rfl
/-- Exact whole-function original/native correspondence for ZeroDimensionModel. -/
theorem ZeroDimensionModel_identity : @HermitianLineCurvatureOriginal.ZeroDimensionModel =
    @HermitianLineCurvatureNative.ZeroDimensionModel := rfl
/-- Exact whole-function original/native correspondence for EmptyModel. -/
theorem EmptyModel_identity : @HermitianLineCurvatureOriginal.EmptyModel.{uE,uM} =
    @HermitianLineCurvatureNative.EmptyModel.{uE,uM} := rfl
/-- Exact whole-function original/native correspondence for ConsumerFamily. -/
theorem ConsumerFamily_identity : @HermitianLineCurvatureOriginal.ConsumerFamily.{uE,uM} =
    @HermitianLineCurvatureNative.ConsumerFamily.{uE,uM} := rfl
/-- Exact whole-function original/native correspondence for CompleteFamily. -/
theorem CompleteFamily_identity :
    @HermitianLineCurvatureOriginal.CompleteFamily.{uE,uM,uF,uV,uW,uA,uE',uN} =
    @HermitianLineCurvatureNative.CompleteFamily.{uE,uM,uF,uV,uW,uA,uE',uN} := rfl
end HermitianCurvatureCorrespondence
