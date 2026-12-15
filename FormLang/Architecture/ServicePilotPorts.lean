import FormLang.Architecture.BootPortSetup

namespace FormLang.Architecture.ServicePilotPorts

export BootPortSetup (bytes check Trace uart pit pic run)

theorem exact_bytes {b : ByteArray} : check b ↔ b.extract 0x10c9 0x1116 = bytes :=
  BootPortSetup.exact_bytes

theorem trace {b : ByteArray} (ok : check b) (al ah : UInt8) (dx : UInt16) :
    run (b.extract 0x10c9 0x1116).data.toList al ah dx = some (uart ++ pit ++ pic) :=
  BootPortSetup.trace ok al ah dx

end FormLang.Architecture.ServicePilotPorts
