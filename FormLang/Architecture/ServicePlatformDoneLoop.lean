import FormLang.Architecture.ServicePlatformDoneCall
import FormLang.Architecture.ServicePlatformDoneSetup
import FormLang.Architecture.ServicePlatformDoneRead

/-! The NUL-terminated DONE loop from the live message pointer. We do not
restart the UART or assume an instruction count for a particular run. -/
namespace FormLang.Architecture.ServicePlatformDoneLoop
open Backend.X64 ServicePlatformDoneStep ServicePlatformDoneLive
open BootSerialReturn (S Within)
open ServicePortLog (writes)
open ServicePlatformPortOrder (Ordered)
open ServicePlatformQueue (cursor)

variable {lsr : Nat → Nat} {B : Nat} {s : S} {i : Nat}

private theorem loop (w : Within B lsr) (bs : Receipt.Bytes) (h : Live s)
    (pc : s.pc = 0x10105a) (ptr : s.x.r 6 = 0x100d94+i) (nz : 0 ∉ bs)
    (len : i + bs.length = 15) (img : (Receipt.banner true ++ [0]).drop i = bs ++ [0]) :
    ∃ t n, Path lsr s t n ∧ t.pc = 0x101066 ∧ t.x.r 3 = s.x.r 3 ∧ Live t ∧ Off s t ∧
      cursor lsr B s.reads bs = some t.reads ∧ writes t.log = writes s.log ++ bs ∧
      n + 3*s.reads = 11*bs.length + 3 + 3*t.reads ∧
      (Ordered lsr s.reads s.log → Ordered lsr t.reads t.log) := by
  induction bs generalizing s i with
  | nil =>
    have a := ServicePlatformDoneImage.message h.text i (by omega)
    have atByte := congrArg (fun xs => xs[0]?) img
    simp only [List.getElem?_drop,Nat.add_zero] at atByte
    rw [atByte] at a
    change _ = 0 at a
    obtain ⟨t,r,jump,_,bx,_,rd,log,h',off⟩ := ServicePlatformDoneRead.load lsr h pc ptr (by omega) a
    refine ⟨t,3,r,by simpa using jump,bx,h',off,?_,?_,?_,?_⟩
    · rw [rd]; rfl
    · rw [log,List.append_nil]
    · rw [rd]; rfl
    · rw [rd,log]; exact id
  | cons c cs ih =>
    have a := ServicePlatformDoneImage.message h.text i (by omega)
    have atByte := congrArg (fun xs => xs[0]?) img
    simp only [List.getElem?_drop,Nat.add_zero] at atByte
    rw [atByte] at a
    change _ = c at a
    have nonzero : c ≠ 0 := by rintro rfl; exact nz List.mem_cons_self
    have next := congrArg (List.drop 1) img
    rw [List.drop_drop] at next
    obtain ⟨u,read,p,si,bx,val,rd,log,hu,off⟩ := ServicePlatformDoneRead.load lsr h pc ptr (by omega) a
    rw [ite_eq_right nonzero] at p
    obtain ⟨v,k,path,top,si',bx',hv,off',poll,wr,cost,order⟩ := ServicePlatformDoneCall.send_ordered w hu p
    have smaller : i+1+cs.length = 15 := by rw [List.length_cons] at len; omega
    obtain ⟨t,n,tail,stop,job,ht,mem,cur,out,price,order'⟩ := ih (i := i+1) hv top (si'.trans si)
      (fun bad => nz (List.mem_cons_of_mem _ bad)) smaller next
    refine ⟨t,_,(read.append path).append tail,stop,job.trans (bx'.trans bx),ht,
      off.trans (off'.trans mem),?_,?_,?_,?_⟩
    · rw [rd] at poll
      unfold cursor
      rw [List.foldlM_cons,poll,Option.bind_eq_bind,Option.bind_some]
      exact cur
    · rw [out,wr,log,val,UInt8.ofNat_toNat,List.append_assoc]; rfl
    · rw [List.length_cons]; omega
    · rw [rd,log] at order
      exact order' ∘ order

/-- Includes the terminator load, TEST and taken JZ. Leaves MOV EAX,EBX
as the next instruction and the existing OUT history intact. -/
theorem banner_ordered (w : Within B lsr) (h : Live s) (pc : s.pc = 0x101044) :
    ∃ t n, Path lsr s t n ∧ t.pc = 0x101066 ∧ t.x.r 3 = 16 ∧ Live t ∧ Off s t ∧
      cursor lsr B s.reads (Receipt.banner true) = some t.reads ∧
      writes t.log = writes s.log ++ Receipt.banner true ∧
      n + 3*s.reads = 171 + 3*t.reads ∧
      (Ordered lsr s.reads s.log → Ordered lsr t.reads t.log) := by
  obtain ⟨u,enter,p,si,bx,rd,log,hu,off⟩ := ServicePlatformDoneSetup.enter lsr h pc
  obtain ⟨t,n,r,stop,status,live,mem,cursor,written,cost,order⟩ :=
    loop (i := 0) w (Receipt.banner true) hu p si (by decide) rfl rfl
  rw [rd] at cost cursor order
  rw [log] at written order
  rw [show (Receipt.banner true).length = 15 from rfl] at cost
  exact ⟨t,_,enter.append r,stop,status.trans bx,live,off.trans mem,cursor,written,by omega,order⟩

theorem banner (w : Within B lsr) (h : Live s) (pc : s.pc = 0x101044) :
    ∃ t n, Path lsr s t n ∧ t.pc = 0x101066 ∧ t.x.r 3 = 16 ∧ Live t ∧ Off s t ∧
      cursor lsr B s.reads (Receipt.banner true) = some t.reads ∧
      writes t.log = writes s.log ++ Receipt.banner true ∧
      n + 3*s.reads = 171 + 3*t.reads := by
  obtain ⟨t,n,a,b,c,d,e,f,g,k,_⟩ := banner_ordered w h pc
  exact ⟨t,n,a,b,c,d,e,f,g,k⟩

#print axioms banner_ordered
#print axioms banner
end FormLang.Architecture.ServicePlatformDoneLoop
