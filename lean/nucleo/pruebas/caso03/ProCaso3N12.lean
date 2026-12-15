import LocCaso3
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso3
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg12extra : Nat := tomaNumero% "datos/P3-12.extra"
noncomputable def pg12M : Mundo := presenta baseL 12 pg12extra

private noncomputable def pg12G : Grupo := tomaGrupo% "datos/P3-12.serie"
private theorem pg12Gf0 : pg12G.t.bien pg12M.n pg12M.w := by decide +kernel
private theorem pg12Gf1 : buscar pg12M pg12G.b pg12G.mascara pg12G.t.a pg12G.d.a pg12G.a := by decide +kernel
private theorem pg12Gf2 : buscar pg12M pg12G.b pg12G.mascara pg12G.t.b pg12G.d.b pg12G.l := by decide +kernel
private theorem pg12Gf3 : buscar pg12M pg12G.b pg12G.mascara pg12G.t.c pg12G.d.c pg12G.c := by decide +kernel
private theorem pg12Gf4 : enlaza pg12M pg12G.t pg12G.d 1 pg12G.u := by decide +kernel
private theorem pg12Gf5 : enlaza pg12M pg12G.t pg12G.d 2 pg12G.v := by decide +kernel
private theorem pg12Gf6 : enlaza pg12M pg12G.t pg12G.d 3 pg12G.w := by decide +kernel
private theorem reglaspg12G : Reglas pg12M pg12G :=
  ⟨pg12Gf0,pg12Gf1,pg12Gf2,pg12Gf3,pg12Gf4,pg12Gf5,pg12Gf6⟩

private noncomputable def pg12F : Placa := tomaPlaca% "datos/P3-12.placa"
private theorem pg12Ff0 : pg12F.normal := by decide +kernel
private theorem pg12Ff1 : sinLetras pg12F.n pg12F.nodos := by decide +kernel
private theorem pg12Ff2 : pg12F.giros := by decide +kernel
private theorem pg12Ff3 : seguidas pg12F.m pg12F.nodos pg12F.cola pg12F.reforzar := by decide +kernel
private theorem pg12Ff4 : presenteEn pg12F.n pg12F.nodos pg12F.pago pg12F.acierto := by decide +kernel
private theorem pg12Ff5 : presenteEn pg12F.n pg12F.nodos pg12F.falta pg12F.fallo := by decide +kernel
private theorem pg12Ff6 : buscar pg12M pg12G.b pg12G.mascara pg12F.idiomas pg12F.destinos pg12F.busqueda := by decide +kernel
private theorem pg12Ff7 : saltos pg12M pg12F.n pg12F.nodos pg12F.falta pg12F.idiomas pg12F.destinos := by decide +kernel
private theorem pg12Ff8 : bordes pg12M.n pg12F.n pg12G.t pg12F.nodos pg12F.pago pg12F.cola := by decide +kernel
private theorem pg12Ff9 : pg12F.publica := by decide +kernel
private theorem listapg12F : Lista pg12M pg12G pg12F :=
  ⟨pg12Ff0,pg12Ff1,pg12Ff2,pg12Ff3,pg12Ff4,pg12Ff5,pg12Ff6,pg12Ff7,pg12Ff8,pg12Ff9⟩

private noncomputable def pg12T : TablaProducto := tomaProducto% "datos/P3-12.prod"
private theorem pg12Tf0 : pg12M.w=28 := by decide +kernel
private theorem pg12Tf1 : acaba pg12M.n pg12T.t := by decide +kernel
private theorem pg12Tf2 : registro pg12M.m pg12T.inicio.cant pg12T.t pg12T.inicio.datos := by decide +kernel
private theorem pg12Tf3 : indica pg12M.m pg12T.lista pg12T.inicio.control := by decide +kernel
private theorem pg12Tf4 : carga pg12M.m pg12T.lista pg12T.t pg12T.v pg12T.completar := by decide +kernel
private theorem pg12Tf5 : buscar pg12M pg12T.b pg12T.mascara pg12T.t.a pg12T.d.x pg12T.da := by decide +kernel
private theorem pg12Tf6 : buscar pg12M pg12T.b pg12T.mascara pg12T.t.b pg12T.d.y pg12T.db := by decide +kernel
private theorem pg12Tf7 : enLetra pg12M pg12T.t pg12T.d 1 pg12T.uno := by decide +kernel
private theorem pg12Tf8 : enLetra pg12M pg12T.t pg12T.d 2 pg12T.dos := by decide +kernel
private theorem pg12Tf9 : enLetra pg12M pg12T.t pg12T.d 3 pg12T.tres := by decide +kernel
private theorem pg12Tf10 : porTres pg12M pg12T.t pg12T.v pg12T.d pg12T.separador := by decide +kernel
private theorem prodpg12T : Probada pg12M pg12T :=
  ⟨pg12Tf0,pg12Tf1,pg12Tf2,pg12Tf3,pg12Tf4,pg12Tf5,pg12Tf6,pg12Tf7,pg12Tf8,pg12Tf9,pg12Tf10⟩

private noncomputable def pg12Y0 : Coleccion Testigo := tomaTestigos% "datos/P3-12-0.ped"
private theorem okpg12Y0 : pg12Y0.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

private noncomputable def pg12Y1 : Coleccion Testigo := tomaTestigos% "datos/P3-12-1.ped"
private theorem okpg12Y1 : pg12Y1.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

private noncomputable def pg12Y2 : Coleccion Testigo := tomaTestigos% "datos/P3-12-2.ped"
private theorem okpg12Y2 : pg12Y2.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

private noncomputable def pg12Y3 : Coleccion Testigo := tomaTestigos% "datos/P3-12-3.ped"
private theorem okpg12Y3 : pg12Y3.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

private noncomputable def pg12Y4 : Coleccion Testigo := tomaTestigos% "datos/P3-12-4.ped"
private theorem okpg12Y4 : pg12Y4.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

private noncomputable def pg12Y5 : Coleccion Testigo := tomaTestigos% "datos/P3-12-5.ped"
private theorem okpg12Y5 : pg12Y5.todas
    (Testigo.ver columnas pg12F.carta pg12T.inicio sinGiros) := by decide +kernel

noncomputable def pg12Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg12Y0) (Coleccion.rama (bancoP pg12Y1) (bancoP pg12Y2))) (Coleccion.rama (bancoP pg12Y3) (Coleccion.rama (bancoP pg12Y4) (bancoP pg12Y5))))

theorem pg12Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg12M A 12) :
    Acredita (Excepcion A columnas) pg12Banco := by
  have a := listapg12F.menu reglaspg12G (M:=A) h
  have u := prodpg12T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (no_gira _) okpg12Y0) (acreditar (aceptaP z a u (no_gira _) okpg12Y1) (aceptaP z a u (no_gira _) okpg12Y2))) (acreditar (aceptaP z a u (no_gira _) okpg12Y3) (acreditar (aceptaP z a u (no_gira _) okpg12Y4) (aceptaP z a u (no_gira _) okpg12Y5))))

#print axioms pg12Verificado

end Particion592.Nucleo.Caso3
