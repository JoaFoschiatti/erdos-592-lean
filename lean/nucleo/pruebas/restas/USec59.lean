import TableroK
namespace Particion592.Nucleo.Superior
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

private noncomputable def s59 : Sector := tomaSector% "datos/U-s59.sec"
private theorem s59f0 : s59.bien maestro := by decide +kernel
private theorem s59f1 : s59.grupo.t.bien maestro.n maestro.w := by decide +kernel
private theorem s59f2 : s59.busca maestro s59.grupo.t.a s59.grupo.d.a s59.grupo.a := by decide +kernel
private theorem s59f3 : s59.busca maestro s59.grupo.t.b s59.grupo.d.b s59.grupo.l := by decide +kernel
private theorem s59f4 : s59.busca maestro s59.grupo.t.c s59.grupo.d.c s59.grupo.c := by decide +kernel
private theorem s59f5 : enlaza maestro s59.grupo.t s59.grupo.d 1 s59.grupo.u := by decide +kernel
private theorem s59f6 : enlaza maestro s59.grupo.t s59.grupo.d 2 s59.grupo.v := by decide +kernel
private theorem s59f7 : enlaza maestro s59.grupo.t s59.grupo.d 3 s59.grupo.w := by decide +kernel
private theorem s59f8 : exporta maestro s59.grupo.k s59.grupo.t s59.grupo.p := by decide +kernel

private theorem control59 : Completa maestro s59 :=
  ⟨s59f0,s59f1,s59f2,s59f3,s59f4,s59f5,s59f6,s59f7,s59f8⟩

noncomputable def bloque59 : Lote := ⟨s59.grupo.k,s59.grupo.p⟩
theorem valida59 : Lote.vale maestro bloque59 := control59.serie
#print axioms valida59

end Particion592.Nucleo.Superior
