import FormLang.Architecture.ServiceResidentAnswerDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Answer
open Backend.X64
open Dispatch.Low (touch)
open Gate (S)
open Packet (Code)
open Scrub.Low (byte)
open ServiceResidentPacked (store base write clear)
open Sys.KService (Response)
open Sys.KResident (Entry)

def ticket (v : XSt) := Publish.ack v (v.r 5)

def record (v : XSt) :=
  let a := Admission.account Admission.bankLayout v (v.r 5)
  ticket v ++ [UInt8.ofNat (v.r 6), UInt8.ofNat (v.r 8)] ++
    Sys.KResident.putLE 8 a.epoch ++ Sys.KResident.putLE 8 a.fuel

theorem wire {ram f nonce n s t fs x e y w b j} {v : XSt}
    (d : Issue.Settled ram f nonce n s t fs x e y w b j)
    (mem : v.m.mem = (Controller.publish b e.frame.owner).m.mem)
    (owner : v.r 5 = e.frame.owner) (reply : encoded v e.response) :
    record v = e.bytes nonce ∧ ticket v = e.ack nonce := by
  rw [← d.output.reply, ← d.output.ticket]
  simp only [record, ticket, Publish.record, Publish.ack, Admission.account,
    owner, reply.1, reply.2, UInt8.ofNat_toNat, mem, Controller.publish, and_self]

#print axioms wire

end FormLang.Architecture.ServiceResidentWitnessElf.Answer
