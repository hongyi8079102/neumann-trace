import DualClosed
namespace PlaneWave

theorem trace_bounds : TraceClaim :=
  GlobalDual.trace_of_action GlobalDual.model_identity

end PlaneWave
