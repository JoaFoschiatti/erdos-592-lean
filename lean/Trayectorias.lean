import Formas

/-!
# Datos que todo resultado de una pareja debe satisfacer

Los dos números de marcas coinciden o el primero supera al segundo
en uno. Se puede añadir esta condición al criterio terminal sin
hacer ninguna hipótesis sobre la elección de los turnos futuros.
-/
noncomputable section
open Set Filter
namespace Particion592.Interaccion
open Proceso

variable {A B I : Type} {p : Proceso A} {q : Proceso B} {m n : ℕ}
  {v : A} {w : B} {h k : Lista}

inductive Sale : Proceso A → A → ℕ → Prop where
  | da (v : A) : Sale (.da v) v 0
  | elige {I : Type} {f : I → Proceso A} {v : A} {n : ℕ} (j : I) :
      Sale (f j) v n → Sale (.elige I f) v n
  | consulta {I : Type} {F : Filter I} {f : I → Proceso A} {v : A} {n : ℕ} (j : I) :
      Sale (f j) v n → Sale (.consulta F f) v n
  | marca {s : Senal} {p : Proceso A} {v : A} {n : ℕ} :
      Sale p v n → Sale (.marca s p) v (n+1)

theorem Sale.ligar {f : A → Proceso B} (h : Sale (p.ligar f) w n) :
    ∃ v i j, Sale p v i ∧ Sale (f v) w j ∧ n=i+j := by
  induction p generalizing n with
  | da v => exact ⟨v,0,n,.da v,h,(Nat.zero_add _).symm⟩
  | elige _ _ ih =>
    rw [Proceso.ligar] at h
    cases h with
    | elige j u =>
      obtain ⟨v,i,t,e,g,k⟩ := ih j u
      exact ⟨_,_,_,.elige j e,g,k⟩
  | consulta _ _ ih =>
    rw [Proceso.ligar] at h
    cases h with
    | consulta j u =>
      obtain ⟨v,i,t,e,g,k⟩ := ih j u
      exact ⟨_,_,_,.consulta j e,g,k⟩
  | marca _ _ ih =>
    rw [Proceso.ligar] at h
    cases h with
    | marca u =>
      obtain ⟨v,i,t,e,g,k⟩ := ih u
      exact ⟨_,_,_,.marca e,g,by omega⟩

def cantidad (m n : ℕ) := m=n ∨ m=n+1

variable {G L : Meta A B}

theorem al_cerrar {l : Lista} (z : ∀ v, Sale p v 0 → G h l v w → L h l v w)
    (e : Vence G (.abierta h p) (.cerrada l w)) :
    Vence L (.abierta h p) (.cerrada l w) := by
  induction p with
  | da x => simp only [Vence,eval,salida,List.append_nil] at e ⊢;exact z _ (.da x) e
  | elige _ _ ih =>
    obtain ⟨j,t⟩ := e
    exact ⟨j,ih j (fun _ u => z _ (.elige j u)) t⟩
  | consulta _ _ ih => exact e.mono fun j w => ih j (fun _ u => z _ (.consulta j u)) w
  | marca => contradiction

def Acaba (p : Proceso A) (q : Proceso B) (G L : Meta A B) :=
  ∀ v w m n l r, Sale p v m → Sale q w n → cantidad m n → G l r v w → L l r v w

theorem convertir (z : Acaba p q G L) (e : Vence G (.abierta h p) (.abierta k q)) :
    Vence L (.abierta h p) (.abierta k q) := by
  induction p generalizing h k q with
  | da v =>
    rw [dar_turno] at e ⊢
    exact al_cerrar (fun _ t => z _ _ _ _ _ _ (.da v) t (.inl rfl)) e
  | elige _ _ ih =>
    obtain ⟨j,t⟩ := e
    exact ⟨j,ih j (fun _ _ _ _ _ _ a => z _ _ _ _ _ _ (.elige j a)) t⟩
  | consulta _ _ ih =>
    exact e.mono fun j t => ih j (fun _ _ _ _ _ _ a => z _ _ _ _ _ _ (.consulta j a)) t
  | marca s p ih =>
    rw [pasar] at e ⊢
    induction q generalizing k with
    | da w =>
      rw [dar_turno] at e ⊢
      exact al_cerrar (fun _ a => z _ _ _ _ _ _ (.marca a) (.da w) (.inr rfl)) e
    | elige _ _ iq =>
      obtain ⟨j,t⟩ := e
      exact ⟨j,iq j (fun _ _ _ _ _ _ a b => z _ _ _ _ _ _ a (.elige j b)) t⟩
    | consulta _ _ iq =>
      exact e.mono fun j t => iq j (fun _ _ _ _ _ _ a b => z _ _ _ _ _ _ a (.consulta j b)) t
    | marca r q =>
      rw [pasar] at e ⊢
      refine ih (fun v w m n l r a b u => z _ _ _ _ _ _ (.marca a) (.marca b) ?_) e
      unfold cantidad at *
      omega

theorem cambiar_valor {Y : Type} (p : Proceso A) (f : A → Y) (G : Meta Y B) (y : Pos B) :
    Vence G (.abierta [] (p.ligar (da ∘ f))) y ↔
      Vence (fun l r v => G l r (f v)) (.abierta [] p) y := by
  rw [Vence,Vence,eval_ligar]
  apply eval_congr
  intro v l t
  simp only [Function.comp_apply,eval,List.append_nil]
  cases t with
  | cerrada => rfl
  | abierta =>
    have a : detras G (f v) l = detras (fun l r v => G l r (f v)) v l := by
      funext t;cases t <;> rfl
    simp only [salida,List.nil_append,a]

theorem registrar {M N : Type} (u : Aux A M) (v : Aux B N)
    (e : Duelo G (Aux.olvida u) (Aux.olvida v)) :
    Duelo (fun l r a b => G l r a.1 b.1) u v := by
  have h := (cambiar_valor u Prod.fst G _).mp e
  apply (intercambio _ _ _ _ _).mpr
  apply pulso_mono _ ((intercambio _ _ _ _ _).mp h)
  intro t g
  exact (cambiar_valor v Prod.fst (cambiar (fun l r a => G l r a.1)) t).mp g

end Particion592.Interaccion
#print axioms Particion592.Interaccion.convertir
#print axioms Particion592.Interaccion.registrar
