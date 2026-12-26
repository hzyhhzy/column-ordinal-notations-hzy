'use strict';
const { chromium }=require('playwright'), path=require('node:path'), fs=require('node:fs');
const assert=require('node:assert/strict'),{pathToFileURL}=require('node:url');
(async()=>{
  const out=path.resolve(__dirname,'../tmp/preview');
  fs.mkdirSync(out,{recursive:true});
  const browser=await chromium.launch({headless:true,chromiumSandbox:true,executablePath:process.env.BROWSER_PATH});
  try {
    const p=await browser.newPage({viewport:{width:1480,height:845}});
    const events=[];
    p.on('pageerror',e=>events.push(e.message));
    await p.goto(pathToFileURL(path.resolve(__dirname,'../ORDINALS.html')).href);
    const size=()=>p.locator('#points tr[data-ord]:visible').count();
    assert.equal(await size(),61);
    const shots=name=>p.screenshot({path:path.join(out,'web'+name+'.png')});
    await shots('start');
    await p.locator('#orig').click();
    assert((await size())>12&&(await size())<34);
    await shots('targets');
    await p.locator('#high').click();
    assert.equal(await size(),20);
    await p.locator('#lowbtn').click();
    assert.equal(await size(),31);
    await p.locator('#all').click();
    await p.locator('#search').fill('030111[2][10]');
    assert.equal(await size(),5);
    await p.locator('#search').fill('1，3，4，2，5，8，10，4，9，14，17，9');
    assert((await size())>0);
    await p.locator('#all').click();
    await p.locator('input[value=y]').uncheck();
    assert.equal(await p.locator('#points [data-k=y]:visible').count(),0);
    await p.locator('#all').click();
    const scroll=async()=>await p.locator('.view').evaluate(v=>v.scrollTo(714,1240));
    await scroll();
    await p.waitForTimeout(140);
    const a=await p.locator('.view').boundingBox(),b=await p.locator('#points th').first().boundingBox();
    assert(Math.abs(a.x-b.x)<3&&Math.abs(a.y-b.y)<3);
    await shots('scroll');
    await p.setViewportSize({width:411,height:840});
    await p.locator('#orig').click();
    await shots('narrow');
    assert(await p.evaluate(()=>document.documentElement.scrollWidth<=window.innerWidth));
    assert.deepEqual(events,[]);
    console.log('All rows, filters, multi-index search, header, first column and 411px view passed.');
  }finally{
    await browser.close();
  }
})().catch(e=>{console.error(e);process.exitCode=1});
