#include "k6.h"
int main(){char b[99];u16 a[16];while(fgets(b,99,stdin)){int n=readg6(b,a);puts(hasK6(a,n)?"1":"0");}}
