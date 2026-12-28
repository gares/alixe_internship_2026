From elpi Require Import elpi.
From mathcomp Require Import all_ssreflect.
From Calc Require Import calc.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma eq_bigr_no_pred [R : Type] [idx : R] [op : R -> R -> R] [I : Type]
    [r : seq I] [F1 F2 : I -> R] :
    (forall i, F1 i = F2 i) ->
  \big[op/idx]_(i <- r) F1 i = \big[op/idx]_(i <- r) F2 i.
Proof. by move=> eqF; apply: eq_bigr => i _. Qed.

Lemma eq_big_all [R : Type] [idx : R] [op : R -> R -> R] [I : eqType]
    [r : seq I] [P1 P2 : pred I] [F1 F2 : I -> R] :
    {in r, P1 =1 P2} -> {in r, forall i, P1 i -> F1 i = F2 i} ->
  \big[op/idx]_(i <- r | P1 i) F1 i = \big[op/idx]_(i <- r | P2 i) F2 i.
Proof.
move=> eqP12 eqF; rw big_seq_cond [RHS]big_seq_cond.
apply: eq_big => i; first by apply: andb_id2l => /eqP12.
by case/andP=> /eqF.
Qed.

Lemma eq_in_map_seq [S : eqType] [T : Type] [f g : S -> T] [s1 s2 : seq S] :
  s1 = s2 -> (forall x, x \in s1 -> f x = g x) -> map f s1 = map g s2.
Proof. by move=> <- eqfg; apply/eq_in_map. Qed.

Lemma eq_foldl [T R : Type] [f g : R -> T -> R] [z1 z2 : R] [s1 s2 : seq T] :
  z1 = z2 -> s1 = s2 -> (forall z x, f z x = g z x) ->
  foldl f z1 s1 = foldl g z2 s2.
Proof. by move=> <- <- eqfg; elim: s1 z1 => //= x s IHs z; rw eqfg. Qed.

Lemma eq_in_foldl [T : eqType] [R : Type] [f g : R -> T -> R] [z1 z2 : R]
    [s1 s2 : seq T] :
    z1 = z2 -> s1 = s2 -> (forall z x, x \in s1 -> f z x = g z x) ->
  foldl f z1 s1 = foldl g z2 s2.
Proof.
move=> <- <-; elim: s1 z1 => //= x s IHs z eqfg.
rw eqfg ?mem_head //; apply: IHs => {}z y s_y.
by apply: eqfg; rw inE s_y orbT.
Qed.

Elpi Accumulate relations.db lp:{{
  % seq.map over an eqType: the side goals are proved for x \in L1
  step_by_context_aux (app [global {{:gref seq.map}},A,B,fun N TA F1,L1] as X1)
                      (app [global {{:gref seq.map}},A,B,fun N TA F2,L2])
                      Y1 Y2 T P' J :-
    coq.elaborate-skeleton A {{eqType}} _ ok,
    step_by_context_aux L1 L2 Y1 Y2 T PL IL,
    ( @pi-decl N TA x\
      instantiate-replacement N TA x Y1 Y2 (Y1' x) (Y2' x),
      coq.string->name "H" H0,
      fresh-name H0 {{lp:x \in lp:L1}} H,
      ( @pi-decl H {{lp:x \in lp:L1}} h\
        step_by_context_aux (F1 x) (F2 x) (Y1' x) (Y2' x) _ (PF x h) IF
      )
    ),
    J is IL + IF,
    transform_proof J X1 {{eq_in_map_seq lp:PL lp:{{fun N TA x\ (fun H {{lp:x \in lp:L1}} h\ PF x h)}}}} P'.

  % seq.map over any type: as for the map of Corelib, which is convertible to it
  step_by_context_aux (app [global {{:gref seq.map}}|Args1])
                      (app [global {{:gref seq.map}}|Args2]) Y1 Y2 T P J :-
    step_by_context_aux (app [global {{:gref ListDef.map}}|Args1])
                        (app [global {{:gref ListDef.map}}|Args2]) Y1 Y2 T P J.

  % foldl over an eqType: the side goals are proved for x \in L1
  step_by_context_aux (app [global {{:gref foldl}},A,R,(fun Nz TR z\ fun Nx TA x\ F1 z x),I1,L1] as X1)
                      (app [global {{:gref foldl}},A,R,(fun Nz TR z\ fun Nx TA x\ F2 z x),I2,L2])
                      Y1 Y2 T P' J :-
    coq.elaborate-skeleton A {{eqType}} _ ok,
    step_by_context_aux I1 I2 Y1 Y2 T PI II,
    step_by_context_aux L1 L2 Y1 Y2 T PL IL,
    ( @pi-decl Nz TR z\
      ( @pi-decl Nx TA x\
        instantiate-replacement Nz TR z Y1 Y2 (Y1' z) (Y2' z),
        instantiate-replacement Nx TA x (Y1' z) (Y2' z) (Y1'' z x) (Y2'' z x),
        coq.string->name "H" H0,
        fresh-name H0 {{lp:x \in lp:L1}} H,
        ( @pi-decl H {{lp:x \in lp:L1}} h\
          step_by_context_aux (F1 z x) (F2 z x) (Y1'' z x) (Y2'' z x) _ (PF z x h) IF
        )
      )
    ),
    J is II + IL + IF,
    transform_proof J X1 {{eq_in_foldl lp:PI lp:PL lp:{{fun Nz TR z\ (fun Nx TA x\ (fun H {{lp:x \in lp:L1}} h\ PF z x h))}}}} P'.

  % foldl over any type
  step_by_context_aux (app [global {{:gref foldl}},A,R,(fun Nz TR z\ fun Nx TA x\ F1 z x),I1,L1] as X1)
                      (app [global {{:gref foldl}},A,R,(fun Nz TR z\ fun Nx TA x\ F2 z x),I2,L2])
                      Y1 Y2 T P' J :-
    step_by_context_aux I1 I2 Y1 Y2 T PI II,
    step_by_context_aux L1 L2 Y1 Y2 T PL IL,
    ( @pi-decl Nz TR z\
      ( @pi-decl Nx TA x\
        instantiate-replacement Nz TR z Y1 Y2 (Y1' z) (Y2' z),
        instantiate-replacement Nx TA x (Y1' z) (Y2' z) (Y1'' z x) (Y2'' z x),
        step_by_context_aux (F1 z x) (F2 z x) (Y1'' z x) (Y2'' z x) _ (PF z x) IF
      )
    ),
    J is II + IL + IF,
    transform_proof J X1 {{eq_foldl lp:PI lp:PL lp:{{fun Nz TR z\ (fun Nx TA x\ PF z x)}}}} P'.

  step_by_context_aux ({{ \big[ lp:Op / lp:Idx ]_( i <- lp:L) lp:(F1 i) }} as X1)
                       {{ @bigop.body lp:B lp:A lp:Idx lp:L lp:{{fun N A x\ {{@BigBody lp:B lp:A lp:x lp:Op true lp:{{F2 x}}}}}}}}
                       %{{ \big[ lp:Op / lp:Idx ]_( i <- lp:L) lp:(F2 i) }}
                       Y1 Y2 _ P' J :-
    X1 = {{ @bigop.body lp:B _ _ _ lp:{{ fun N A _}} }},
    coq.elaborate-skeleton A {{eqType}} _ ok,
    ( @pi-decl N A x\
      instantiate-replacement N A x Y1 Y2 (Y1' x) (Y2' x),
      coq.string->name "H" H0,
      fresh-name H0 {{lp:x \in lp:L}} H,
      ( @pi-decl H {{lp:x \in lp:L}} h\
        step_by_context_aux (F1 x) (F2 x) (Y1' x) (Y2' x) _ (Prf x h) IF
      )
    ),
    J is IF,
    transform_proof J X1 {{eq_big_seq lp:{{fun N A F2}} lp:{{fun N A x\ (fun H {{lp:x \in lp:L}} h\ Prf x h)}}}} P'.

  step_by_context_aux ({{ \big[ lp:Op / lp:Idx ]_( i <- lp:L| lp:(P1 i)) lp:(F1 i) }} as X1)
                       {{ @bigop.body lp:B lp:A lp:Idx lp:L lp:{{fun N A x\ {{@BigBody lp:B lp:A lp:x lp:Op lp:{{P2 x}} lp:{{F2 x}}}}}}}}
                       %{{ \big[ lp:Op / lp:Idx ]_( i <- lp:L | lp:(P2 i)) lp:(F2 i) }}
                       Y1 Y2 _ P' J :-
    X1 = {{ @bigop.body _ _ _ _ lp:{{ fun N A _}} }},
    coq.elaborate-skeleton A {{eqType}} _ ok,
    ( @pi-decl N A x\
      instantiate-replacement N A x Y1 Y2 (Y1' x) (Y2' x),
      coq.string->name "H" H0,
      fresh-name H0 {{lp:x \in lp:L}} H,
      ( @pi-decl H {{lp:x \in lp:L}} h\ 
        step_by_context_aux (P1 x) (P2 x) (Y1' x) (Y2' x) _ (PP x h) IP,
        fresh-name H0 (P1 x) H',
        ( @pi-decl H' (P1 x) h'\
          step_by_context_aux (F1 x) (F2 x) (Y1' x) (Y2' x) _ (PF x h h') IF
        )
      )
    ),
    J is IP + IF,
    transform_proof J X1 {{eq_big_all lp:{{fun N A x\ (fun H {{lp:x \in lp:L}} h\ PP x h)}} lp:{{fun N A x\ (fun H {{lp:x \in lp:L}} h\ (fun H' (P1 x) h'\ PF x h h'))}}}} P'.

  step_by_context_aux ({{ \big[ lp:Op / lp:Idx ]_( i <- lp:L) lp:(F1 i) }} as X1)
                       {{ @bigop.body lp:B lp:A lp:Idx lp:L lp:{{fun N A x\ {{@BigBody lp:B lp:A lp:x lp:Op true lp:{{F2 x}}}}}}}}
                       %{{ \big[ lp:Op / lp:Idx ]_( i <- lp:L) lp:(F2 i) }}
                       Y1 Y2 _ P' J :-
    X1 = {{ @bigop.body lp:B _ _ _ lp:{{ fun N A _}} }},
    coq.typecheck Idx B ok,
    (@pi-decl N A x\
        instantiate-replacement N A x Y1 Y2 (Y1' x) (Y2' x),
        step_by_context_aux (F1 x) (F2 x) (Y1' x)  (Y2' x) _ (Prf x) IF
    ),
    J is IF,
    transform_proof J X1 {{eq_bigr_no_pred lp:{{fun N A x\ Prf x }}}} P'.

  step_by_context_aux ({{ \big[ lp:Op / lp:Idx ]_( i <- lp:L| lp:(P1 i)) lp:(F1 i) }} as X1)
                       {{ @bigop.body lp:B lp:A lp:Idx lp:L lp:{{fun N A x\ {{@BigBody lp:B lp:A lp:x lp:Op lp:{{P2 x}} lp:{{F2 x}}}}}}}}
                       %{{ \big[ lp:Op / lp:Idx ]_( i <- lp:L | lp:(P2 i)) lp:(F2 i) }}
                       Y1 Y2 _ P' J :-
    X1 = {{ @bigop.body lp:B _ _ _ lp:{{ fun N A _}} }},
    coq.typecheck Idx B ok,
    (@pi-decl N A x\
      coq.string->name "H" H0,
      fresh-name H0 (P x) H,
      instantiate-replacement N A x Y1 Y2 (Y1' x) (Y2' x),
      step_by_context_aux (P1 x) (P2 x) (Y1' x) (Y2' x) _ (PP x) IP,
      ( @pi-decl H (P1 x) h\
        step_by_context_aux (F1 x) (F2 x) (Y1' x) (Y2' x) _ (PF x h) IF
      )
    ),
    J is IF + IP,
    transform_proof J X1 {{eq_big lp:{{fun N A P2}} lp:{{fun N A F2}} lp:{{fun N A PP}} lp:{{fun N A x\ (fun H (P x) h\ PF x h)}}}} P'.
}}.