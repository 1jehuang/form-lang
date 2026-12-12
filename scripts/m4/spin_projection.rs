//! Include the actual kernel plan, then check the total-map specialization
//! used by FormLang.Sys.Tso.Verus.SpinPlan, not a separately copied plan.
#![feature(proc_macro_hygiene)]
#![allow(dead_code, unused_imports)]
use vstd::prelude::*;
mod spinlock_plan;
use spinlock_plan::*;
verus! {
spec fn total(s: St) -> bool { forall|j: nat| #[trigger] s.pc.dom().contains(j) }

proof fn projection(s: St, x: Step, j: nat)
    requires total(s),
    ensures
        total(next(s,x)),
        enabled(s,x) == match x {
            Step::Cas(i,_) => s.pc[i] != Pc::Held,
            Step::Drop(i) => s.pc[i] == Pc::Held,
            Step::Unlock(i) => s.pc[i] == Pc::Held,
        },
        next(s,x).word == match x {
            Step::Cas(_,sp) => s.word || !sp,
            _ => false,
        },
        next(s,x).pc[j] == match x {
            Step::Cas(i,sp) => if j == i && !s.word && !sp { Pc::Held } else { s.pc[j] },
            Step::Drop(i) => if j == i { Pc::Idle } else { s.pc[j] },
            Step::Unlock(i) => if j == i { Pc::Window } else { s.pc[j] },
        },
{
    match x { Step::Cas(_,_) => {}, Step::Drop(_) => {}, Step::Unlock(_) => {} }
}

proof fn simulation(s: St, xs: Seq<Step>)
    requires total(s), valid(s,xs),
    ensures total(run(s,xs)),
    decreases xs.len(),
{
    if xs.len() > 0 {
        projection(s,xs[0],0);
        simulation(next(s,xs[0]),xs.drop_first());
    }
}

proof fn postcondition(s: St, xs: Seq<Step>, i: nat, j: nat)
    requires total(s), !s.word, forall|t: nat| #[trigger] s.pc[t] == Pc::Idle, valid(s,xs),
    ensures
        run(s,xs).pc[i] == Pc::Held && run(s,xs).pc[j] == Pc::Held ==> i == j,
        run(s,xs).word == (exists|t: nat| #[trigger] run(s,xs).pc[t] == Pc::Held),
{
    simulation(s,xs);
    lemma_init(s.pc);
    lemma_trace_inv(s,xs);
}
}
fn main() {}
