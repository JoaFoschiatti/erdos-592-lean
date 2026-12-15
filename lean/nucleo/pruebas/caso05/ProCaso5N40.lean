import LocCaso5
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg40extra : Nat := tomaNumero% "datos/P5-40.extra"
noncomputable def pg40M : Mundo := presenta baseL 40 pg40extra

private noncomputable def pg40G : Grupo := tomaGrupo% "datos/P5-40.serie"
private theorem pg40Gf0 : pg40G.t.bien pg40M.n pg40M.w := by decide +kernel
private theorem pg40Gf1 : buscar pg40M pg40G.b pg40G.mascara pg40G.t.a pg40G.d.a pg40G.a := by decide +kernel
private theorem pg40Gf2 : buscar pg40M pg40G.b pg40G.mascara pg40G.t.b pg40G.d.b pg40G.l := by decide +kernel
private theorem pg40Gf3 : buscar pg40M pg40G.b pg40G.mascara pg40G.t.c pg40G.d.c pg40G.c := by decide +kernel
private theorem pg40Gf4 : enlaza pg40M pg40G.t pg40G.d 1 pg40G.u := by decide +kernel
private theorem pg40Gf5 : enlaza pg40M pg40G.t pg40G.d 2 pg40G.v := by decide +kernel
private theorem pg40Gf6 : enlaza pg40M pg40G.t pg40G.d 3 pg40G.w := by decide +kernel
private theorem reglaspg40G : Reglas pg40M pg40G :=
  ⟨pg40Gf0,pg40Gf1,pg40Gf2,pg40Gf3,pg40Gf4,pg40Gf5,pg40Gf6⟩

private noncomputable def pg40F : Placa := tomaPlaca% "datos/P5-40.placa"
private theorem pg40Ff0 : pg40F.normal := by decide +kernel
private theorem pg40Ff1 : sinLetras pg40F.n pg40F.nodos := by decide +kernel
private theorem pg40Ff2 : pg40F.giros := by decide +kernel
private theorem pg40Ff3 : seguidas pg40F.m pg40F.nodos pg40F.cola pg40F.reforzar := by decide +kernel
private theorem pg40Ff4 : presenteEn pg40F.n pg40F.nodos pg40F.pago pg40F.acierto := by decide +kernel
private theorem pg40Ff5 : presenteEn pg40F.n pg40F.nodos pg40F.falta pg40F.fallo := by decide +kernel
private theorem pg40Ff6 : buscar pg40M pg40G.b pg40G.mascara pg40F.idiomas pg40F.destinos pg40F.busqueda := by decide +kernel
private theorem pg40Ff7 : saltos pg40M pg40F.n pg40F.nodos pg40F.falta pg40F.idiomas pg40F.destinos := by decide +kernel
private theorem pg40Ff8 : bordes pg40M.n pg40F.n pg40G.t pg40F.nodos pg40F.pago pg40F.cola := by decide +kernel
private theorem pg40Ff9 : pg40F.publica := by decide +kernel
private theorem listapg40F : Lista pg40M pg40G pg40F :=
  ⟨pg40Ff0,pg40Ff1,pg40Ff2,pg40Ff3,pg40Ff4,pg40Ff5,pg40Ff6,pg40Ff7,pg40Ff8,pg40Ff9⟩

private noncomputable def pg40T : TablaProducto := tomaProducto% "datos/P5-40.prod"
private theorem pg40Tf0 : pg40M.w=28 := by decide +kernel
private theorem pg40Tf1 : acaba pg40M.n pg40T.t := by decide +kernel
private theorem pg40Tf2 : registro pg40M.m pg40T.inicio.cant pg40T.t pg40T.inicio.datos := by decide +kernel
private theorem pg40Tf3 : indica pg40M.m pg40T.lista pg40T.inicio.control := by decide +kernel
private theorem pg40Tf4 : carga pg40M.m pg40T.lista pg40T.t pg40T.v pg40T.completar := by decide +kernel
private theorem pg40Tf5 : buscar pg40M pg40T.b pg40T.mascara pg40T.t.a pg40T.d.x pg40T.da := by decide +kernel
private theorem pg40Tf6 : buscar pg40M pg40T.b pg40T.mascara pg40T.t.b pg40T.d.y pg40T.db := by decide +kernel
private theorem pg40Tf7 : enLetra pg40M pg40T.t pg40T.d 1 pg40T.uno := by decide +kernel
private theorem pg40Tf8 : enLetra pg40M pg40T.t pg40T.d 2 pg40T.dos := by decide +kernel
private theorem pg40Tf9 : enLetra pg40M pg40T.t pg40T.d 3 pg40T.tres := by decide +kernel
private theorem pg40Tf10 : porTres pg40M pg40T.t pg40T.v pg40T.d pg40T.separador := by decide +kernel
private theorem prodpg40T : Probada pg40M pg40T :=
  ⟨pg40Tf0,pg40Tf1,pg40Tf2,pg40Tf3,pg40Tf4,pg40Tf5,pg40Tf6,pg40Tf7,pg40Tf8,pg40Tf9,pg40Tf10⟩

private noncomputable def pg40Y0 : Coleccion Testigo := tomaTestigos% "datos/P5-40-0.ped"
private theorem okpg40Y0 : pg40Y0.todas
    (Testigo.ver columnas pg40F.carta pg40T.inicio sinGiros) := by decide +kernel

private noncomputable def pg40Y1 : Coleccion Testigo := tomaTestigos% "datos/P5-40-1.ped"
private theorem okpg40Y1 : pg40Y1.todas
    (Testigo.ver columnas pg40F.carta pg40T.inicio sinGiros) := by decide +kernel

private noncomputable def pg40Y2 : Coleccion Testigo := tomaTestigos% "datos/P5-40-2.ped"
private theorem okpg40Y2 : pg40Y2.todas
    (Testigo.ver columnas pg40F.carta pg40T.inicio sinGiros) := by decide +kernel

private noncomputable def pg40Y3 : Coleccion Testigo := tomaTestigos% "datos/P5-40-3.ped"
private theorem okpg40Y3 : pg40Y3.todas
    (Testigo.ver columnas pg40F.carta pg40T.inicio sinGiros) := by decide +kernel

private noncomputable def pg40Y4 : Coleccion Testigo := tomaTestigos% "datos/P5-40-4.ped"
private theorem okpg40Y4 : pg40Y4.todas
    (Testigo.ver columnas pg40F.carta pg40T.inicio sinGiros) := by decide +kernel

noncomputable def pg40Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg40Y0) (bancoP pg40Y1)) (Coleccion.rama (bancoP pg40Y2) (Coleccion.rama (bancoP pg40Y3) (bancoP pg40Y4))))

theorem pg40Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg40M A 40) :
    Acredita (Excepcion A columnas) pg40Banco := by
  have a := listapg40F.menu reglaspg40G (M:=A) h
  have u := prodpg40T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg40Y0) (aceptaP z a u (no_gira _) okpg40Y1)) (acreditar (aceptaP z a u (no_gira _) okpg40Y2) (acreditar (aceptaP z a u (no_gira _) okpg40Y3) (aceptaP z a u (no_gira _) okpg40Y4))))

#print axioms pg40Verificado

end Particion592.Nucleo.Caso5
