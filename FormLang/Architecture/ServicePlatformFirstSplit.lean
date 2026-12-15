import FormLang.Architecture.ServicePlatformFirstCode

namespace FormLang.Architecture.ServicePlatformFirstSplit

def before : ByteArray := PairedImage.resumeSetup.extract 0 15
def after : ByteArray := PairedImage.resumeSetup.extract 15 37

theorem blocks {m} (h : ServicePlatformFirstCode.Text m) :
    ServiceLoader.block m 0x100337 15 = before.data.toList ∧
    ServiceLoader.block m 0x100346 22 = after.data.toList := by
  exact ⟨congrArg (List.take 15) h.resume, congrArg (List.drop 15) h.resume⟩

theorem operands :
    Sys.KBootPages.le PairedImage.firstJob 1 4 = 0x109000 ∧
    0x100125 + Sys.KBootPages.le PairedImage.firstJob 6 4 = 0x100337 ∧
    Sys.KBootPages.le before 4 4 = 0x101128 ∧
    Sys.KBootPages.le before 11 1 = 8 ∧
    Sys.KBootPages.le after 3 4 = 16384 ∧
    Sys.KBootPages.le after 11 4 = 0x1010c4 ∧
    Sys.KBootPages.le after 18 4 = 176 := by
  decide

end FormLang.Architecture.ServicePlatformFirstSplit
